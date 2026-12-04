import Domain
open L4YAML L4YAML.Surface R2Domain
namespace R2Bare
set_option maxHeartbeats 300000

abbrev slot (rest : List Char) (col : Nat) : SurfPos := ⟨'\n' :: (landing rest).chars,col+1⟩


theorem widthBound {k : Nat} {r : List Char} {q : SurfPos} (h : SIndent k (landing r) q) : k ≤ 2 := by
  unfold landing at h
  cases h <;> repeat' first | omega | cases ‹SIndent _ _ _›


theorem noInline {r c q} (h : SSeparateInLine (slot r c) q) : False := by
  cases h <;> cases ‹GPlus SSWhite _ _› <;> cases ‹SSWhite _ _›


theorem noLines {r c q k} (wide : 2 < k) (h : SSeparateLines k (slot r c) q) : False := by
  cases h
  · have eq := uniqueStart r c _ ‹SSLComments _ _›
    subst_vars
    cases ‹SFlowLinePrefix _ _ _›
    have := widthBound ‹SIndent k _ _›
    omega
  · exact noInline ‹SSeparateInLine _ _›


theorem noPlain {r c q} (h : SNsPlainOneLine .blockKey (slot r c) q) : False := by
  cases h
  cases ‹SNsPlainFirst .blockKey (slot r c) _›
  exact (by intro s; exact s.1 (by decide) : ¬ isNsPlainSafe .blockKey '\n') ‹isNsPlainSafe .blockKey '\n'›

theorem noProps {r c q k ctx} (h : SCNsProperties k ctx (slot r c) q) : False := by
  cases h <;> first | cases ‹SCNsTagProperty (slot r c) _› | cases ‹SCNsAnchorProperty (slot r c) _›

theorem noContent {r c q} (h : SFlowContent 0 .blockKey (slot r c) q) : False := by
  cases h
  · exact noPlain ‹SNsPlain 0 .blockKey (slot r c) _›
  · cases ‹SFlowSequence _ _ (slot r c) _› <;> cases ‹GLit '[' (slot r c) _›
  · cases ‹SFlowMapping _ _ (slot r c) _› <;> cases ‹GLit '{' (slot r c) _›
  · cases ‹SCSingleQuoted _ _ (slot r c) _› <;> cases ‹GLit '\'' (slot r c) _›
  · cases ‹SCDoubleQuoted _ _ (slot r c) _› <;> cases ‹GLit '"' (slot r c) _›

theorem noFlowKey {r c q} (h : SFlowNode 0 .blockKey (slot r c) q) : False := by
  cases h <;> first
    | cases ‹SCNsAliasNode (slot r c) _›
    | exact noContent ‹SFlowContent _ _ (slot r c) _›
    | exact noProps ‹SCNsProperties _ _ (slot r c) _›

theorem noKey {r c q} (h : SImplicitKey (slot r c) q) : False := by
  cases h <;> first
    | exact noFlowKey ‹SFlowNode _ _ (slot r c) _›
    | exact noPlain ‹SNsPlainOneLine .blockKey (slot r c) _›
#print axioms noKey
end R2Bare
