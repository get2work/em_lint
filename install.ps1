#requires -Version 5.1
$ErrorActionPreference = 'Stop'

function Get-ReleaseBytes([uri]$Uri, [long]$Limit) {
    Write-Host "Fetching $Uri"
    $handler = [Net.Http.HttpClientHandler]::new()
    $handler.AllowAutoRedirect = $false
    if ($PSVersionTable.PSEdition -eq 'Desktop') {
        $handler.SslProtocols = [Security.Authentication.SslProtocols]::Tls12
    }
    $client = [Net.Http.HttpClient]::new($handler)
    try {
        $client.DefaultRequestHeaders.UserAgent.ParseAdd('em_lint-installer')
        $client.MaxResponseContentBufferSize = $Limit
        for ($i = 0; $i -le 5; $i++) {
            if ($Uri.Scheme -ne 'https' -or $Uri.Host -notin @(
                'api.github.com', 'github.com', 'release-assets.githubusercontent.com', 'objects.githubusercontent.com'
            )) {
                throw 'Unexpected GitHub redirect.'
            }
            $response = $client.GetAsync($Uri).GetAwaiter().GetResult()
            try {
                $status = [int]$response.StatusCode
                if ($status -eq 200) {
                    return ,$response.Content.ReadAsByteArrayAsync().GetAwaiter().GetResult()
                }
                if ($status -notin 301, 302, 303, 307, 308 -or !$response.Headers.Location) {
                    throw "GitHub download failed (HTTP $status)."
                }
                $Uri = [uri]::new($Uri, $response.Headers.Location)
            } finally {
                $response.Dispose()
            }
        }
        throw 'Too many GitHub redirects.'
    } finally {
        $client.Dispose()
    }
}

function Get-ReleaseDigest([string]$Sums, [string]$Asset) {
    $digest = $null
    foreach ($line in $Sums -split '\r?\n') {
        if (!$line) { continue }
        if ($line -cnotmatch '\A([0-9A-Fa-f]{64}) [ *]([^\r\n]+)\z') {
            throw 'Invalid GNU checksum in SHA256SUMS.txt.'
        }
        if ($Matches[2].Equals($Asset)) {
            if ($digest) { throw "Duplicate checksum for $Asset." }
            $digest = $Matches[1]
        }
    }
    if (!$digest) { throw "Missing checksum for $Asset." }
    return $digest
}

function Add-UserPath([string]$Bin) {
    $answer = Read-Host "Add $Bin to your user PATH? [y/N]"
    if ($answer -notin 'y', 'yes') {
        Write-Host "PATH unchanged. Add $Bin to your user PATH manually to use em_lint by name."
        return
    }
    $key = [Microsoft.Win32.Registry]::CurrentUser.CreateSubKey('Environment')
    try {
        $raw = $key.GetValue('Path', $null, [Microsoft.Win32.RegistryValueOptions]::DoNotExpandEnvironmentNames)
        $kind = [Microsoft.Win32.RegistryValueKind]::ExpandString
        if ($null -ne $raw) {
            $kind = $key.GetValueKind('Path')
            if ($kind -notin 'String', 'ExpandString') { throw 'Unexpected user PATH registry type.' }
            foreach ($entry in $raw.Split(';')) {
                $dir = [Environment]::ExpandEnvironmentVariables($entry.Trim().Trim('"'))
                if ($dir.Replace('/', '\').TrimEnd('\') -eq $Bin) {
                    Write-Host 'Already on your user PATH.'
                    return
                }
            }
        }
        if ($raw -and !$raw.EndsWith(';')) { $raw += ';' }
        $key.SetValue('Path', "$raw$Bin", $kind)
        Write-Host 'Added to your user PATH. Sign out and back in for the change to take effect.'
    } finally {
        $key.Dispose()
    }
}

if ([Environment]::OSVersion.Platform -ne 'Win32NT' -or
    [Runtime.InteropServices.RuntimeInformation]::OSArchitecture -ne 'X64') {
    throw 'This installer requires Windows x64.'
}
if ($env:LOCALAPPDATA -notmatch '\A[A-Za-z]:[\\/]' -or $env:LOCALAPPDATA.Contains(';')) {
    throw 'Expected an absolute LOCALAPPDATA directory without semicolons.'
}
$bin = [IO.Path]::GetFullPath((Join-Path $env:LOCALAPPDATA 'Programs\em_lint\bin'))
$target = Join-Path $bin 'em_lint.exe'
if ((Get-Command em_lint -ListImported -ErrorAction SilentlyContinue) -or (Test-Path -LiteralPath $target)) {
    throw 'em_lint already exists. To update your existing installation, run em_lint --update.'
}
if ((Test-Path -LiteralPath $bin) -and (![IO.Directory]::Exists($bin) -or [IO.Directory]::GetFileSystemEntries($bin).Length)) {
    throw "Refusing to use an occupied destination: $bin"
}

Write-Host "Installing the latest stable em_lint release to $target"
Add-Type -AssemblyName System.Net.Http
$metadata = Get-ReleaseBytes 'https://api.github.com/repos/get2work/em_lint/releases/latest' 1MB
$release = ConvertFrom-Json -InputObject ([Text.Encoding]::UTF8.GetString($metadata))
$tag = $release.tag_name
if ($release -is [array] -or $release.draft -isnot [bool] -or $release.draft -or
    $release.prerelease -isnot [bool] -or $release.prerelease -or $tag -isnot [string] -or
    $tag -cnotmatch '\Av(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\.(0|[1-9][0-9]*)\z') {
    throw 'Expected a published stable GitHub release tagged vX.Y.Z.'
}
$url = "https://github.com/get2work/em_lint/releases/download/$tag"
$asset = 'em_lint-windows-x64.exe'
$sums = Get-ReleaseBytes "$url/SHA256SUMS.txt" 64KB
$expected = Get-ReleaseDigest ([Text.Encoding]::UTF8.GetString($sums)) $asset
$bytes = Get-ReleaseBytes "$url/$asset" 64MB
$sha = [Security.Cryptography.SHA256]::Create()
try {
    $actual = [BitConverter]::ToString($sha.ComputeHash($bytes)).Replace('-', '')
} finally {
    $sha.Dispose()
}
if (!$bytes.Length -or $actual -ne $expected) { throw "SHA-256 verification failed for $asset." }
Write-Host "Verified $asset SHA-256: $actual"

[void][IO.Directory]::CreateDirectory($bin)
$stage = Join-Path $bin ([IO.Path]::GetRandomFileName())
$stream = [IO.File]::Open($stage, [IO.FileMode]::CreateNew, [IO.FileAccess]::Write)
try {
    try {
        $stream.Write($bytes, 0, $bytes.Length)
    } finally {
        $stream.Dispose()
    }
    [IO.File]::Move($stage, $target)
} catch {
    [IO.File]::Delete($stage)
    throw
}
Write-Host "Installed em_lint $tag at $target"
Add-UserPath $bin
