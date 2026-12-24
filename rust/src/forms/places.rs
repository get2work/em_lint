use super::Forms;
use crate::base::constexpr_arms;

impl Forms<'_> {
    pub(super) fn is_in_dead_arm(&self, i: usize) -> bool {
        let at = self.tokens.at(i);
        constexpr_arms(&self.unit.text).iter().any(|arm| (arm.start..arm.end).contains(&at) && arm.live != Some(true))
    }
}
