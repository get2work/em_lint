use crate::base::{merge_spans, span_index, HashMap, HashSet, SpanIndex};
use crate::model::program::{DeclKind, Init, ScopeId};
use crate::model::syntax::{ExprId, ExprKind};
use crate::model::typer::Typer;
use crate::model::words::Symbol;

impl Typer {
    pub fn replaced_defaults(&self) -> SpanIndex {
        let mut constructors: HashMap<ScopeId, (usize, HashMap<Symbol, usize>)> = HashMap::default();
        for one in self.program.decls.iter().filter(|one| one.kind == DeclKind::Constructor) {
            let given: HashSet<Symbol> = self
                .program
                .list::<ExprId>(one.inits)
                .filter_map(|init| {
                    let ExprKind::MemberInit { path, .. } = self.program.expr_kind(init) else { return None };
                    self.program.path(path).last().map(|part| part.name)
                })
                .collect();
            let (count, gives) = constructors.entry(one.scope).or_default();
            *count += 1;
            for name in given {
                *gives.entry(name).or_default() += 1;
            }
        }
        let fields = self.program.decls.iter().filter(|field| field.kind == DeclKind::Field);
        let spans = fields.filter_map(|field| {
            let (Init::Value(value) | Init::Braces(value)) = field.init else { return None };
            let (count, gives) = constructors.get(&field.scope)?;
            let span = self.program.expr_span(value);
            (gives.get(&field.name) == Some(count)).then_some((span.start as usize, span.end as usize))
        });
        span_index(merge_spans(spans))
    }
}
