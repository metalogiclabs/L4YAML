import GrammarTrackedQuoteAccept
import Tests.Guards.Proofs.DoubleQuotedWalk
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.DoubleQuotedWalk
open L4YAML.Tests.Guards.QuotedSites (dispatch_escapes dq_escapes)
namespace L4YAML.Tests.Guards.GrammarQuotedSiteSafety

/-- The exact original grammar lexeme is sufficient to exclude each of
these native refusals, independently of the indentation/fold recipe. -/
lemma actual_walk {L : Lex} {k n : Nat} {ctx : YamlContext} {p : ScannerState} {q r : SurfPos} {e : ScanError}
    (hR : L.Reads) (hr : L.Raises k) (hq : ScannerSurfCorr p q) (hpk : p.peek?=some '"')
    (hg : SCDoubleQuoted n ctx q r) (h : scanNextToken_dispatchContent p '"'=.error e) : e.ctorIdx ≠ k := by
  intro hk
  obtain ⟨rest,rfl,hf⟩ := dispatch_walk (Lex.pos_ws hR) hr hq hpk h hk
  exact absurd (Lex.dq_reads hR hg) (by simp [hf])

lemma actual_not_2 {p : ScannerState} {q r : SurfPos} {e : ScanError} {n : Nat} {ctx : YamlContext}
    (hq : ScannerSurfCorr p q) (hpk : p.peek?=some '"') (hg : SCDoubleQuoted n ctx q r)
    (h : scanNextToken_dispatchContent p '"'=.error e) : e.ctorIdx ≠ 2 :=
  actual_walk (L:=closes) ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
    ⟨fun _ => rfl,fun h => (by cases h),fun _ hpk hp h4 => (by have := escape_ctors hpk hp; omega),
      fun _ h => (by cases h),by decide⟩ hq hpk hg h
lemma actual_not_3 {p : ScannerState} {q r : SurfPos} {e : ScanError} {n : Nat} {ctx : YamlContext}
    (hq : ScannerSurfCorr p q) (hpk : p.peek?=some '"') (hg : SCDoubleQuoted n ctx q r)
    (h : scanNextToken_dispatchContent p '"'=.error e) : e.ctorIdx ≠ 3 :=
  actual_walk (L:=escapes) ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
    ⟨fun h => (by cases h),fun _ => rfl,fun _ hpk hp h4 => (by have := escape_ctors hpk hp; omega),
      fun _ h => (by cases h),by decide⟩ hq hpk hg h
lemma actual_not_4 {p : ScannerState} {q r : SurfPos} {e : ScanError} {n : Nat} {ctx : YamlContext}
    (hq : ScannerSurfCorr p q) (hpk : p.peek?=some '"') (hg : SCDoubleQuoted n ctx q r)
    (h : scanNextToken_dispatchContent p '"'=.error e) : e.ctorIdx ≠ 4 := by
  intro hk
  obtain ⟨rest,rfl,hf⟩ := dispatch_escapes hq hpk h hk
  exact absurd (dq_escapes hg) (by simp [hf])
lemma actual_not_5 {p : ScannerState} {q r : SurfPos} {e : ScanError} {n : Nat} {ctx : YamlContext}
    (hq : ScannerSurfCorr p q) (hpk : p.peek?=some '"') (hg : SCDoubleQuoted n ctx q r)
    (h : scanNextToken_dispatchContent p '"'=.error e) : e.ctorIdx ≠ 5 :=
  actual_walk hexRun_reads hexRun_raises hq hpk hg h
lemma actual_not_6 {p : ScannerState} {q r : SurfPos} {e : ScanError} {n : Nat} {ctx : YamlContext}
    (hq : ScannerSurfCorr p q) (hpk : p.peek?=some '"') (hg : SCDoubleQuoted n ctx q r)
    (h : scanNextToken_dispatchContent p '"'=.error e) : e.ctorIdx ≠ 6 :=
  actual_walk scalarRun_reads scalarRun_raises hq hpk hg h
lemma actual_not_23 {p : ScannerState} {q r : SurfPos} {e : ScanError} {n : Nat} {ctx : YamlContext}
    (hq : ScannerSurfCorr p q) (hpk : p.peek?=some '"') (hg : SCDoubleQuoted n ctx q r)
    (h : scanNextToken_dispatchContent p '"'=.error e) : e.ctorIdx ≠ 23 :=
  actual_walk printable_reads
    ⟨fun h => (by cases h),fun h => (by cases h),fun _ hpk hp h4 => (by have := escape_ctors hpk hp; omega),
      fun c _ h1 h2 => (by simp [printable,h1,h2]),by decide⟩ hq hpk hg h

/-- The six lexical validations at a determined exact original quote do not
require Owed, an assumed source reading, or a successful dispatch. -/
theorem six_sites {p : ScannerState} {q r : SurfPos} {e : ScanError} {n : Nat} {ctx : YamlContext}
    (hq : ScannerSurfCorr p q) (hpk : p.peek?=some '"') (hg : SCDoubleQuoted n ctx q r)
    (h : scanNextToken_dispatchContent p '"'=.error e) :
    e.ctorIdx ≠ 2 ∧ e.ctorIdx ≠ 3 ∧ e.ctorIdx ≠ 4 ∧ e.ctorIdx ≠ 5 ∧ e.ctorIdx ≠ 6 ∧ e.ctorIdx ≠ 23 :=
  ⟨actual_not_2 hq hpk hg h,actual_not_3 hq hpk hg h,actual_not_4 hq hpk hg h,
   actual_not_5 hq hpk hg h,actual_not_6 hq hpk hg h,actual_not_23 hq hpk hg h⟩

#print axioms six_sites
end L4YAML.Tests.Guards.GrammarQuotedSiteSafety
