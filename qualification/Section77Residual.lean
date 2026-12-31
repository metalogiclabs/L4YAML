import Tests.Guards.Proofs.IffGapCensus
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.IffGapCensus
namespace L4YAML.Tests.Guards.Section77Residual

/-- The original 97-obligation target, not a rephrased weaker claim. -/
def Section77 : Prop :=
  ∀ input : String, (∃ docs, parseYaml input = .ok docs) ↔ ExactSurfaceLanguage input ∧ TraceWellFormed input

def ScannerComplete : Prop :=
  ∀ input, ExactSurfaceLanguage input → TraceWellFormed input → ∃ tokens, scan input = .ok tokens

lemma all_original_shape (h27 : ShapeAt 27) (h28 : ShapeAt 28) (h30 : ShapeAt 30)
    (h36 : ShapeAt 36) (h41 : ShapeAt 41) : ∀ k, k < errorCtors → ShapeAt k := by
  intro k hk
  unfold errorCtors at hk
  have hcases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 ∨ k=24 ∨ k=25 ∨ k=26 ∨ k=27 ∨ k=28 ∨ k=29 ∨ k=30 ∨ k=31 ∨ k=32 ∨ k=33 ∨ k=34 ∨ k=35 ∨ k=36 ∨ k=37 ∨ k=38 ∨ k=39 ∨ k=40 ∨ k=41 ∨ k=42 ∨ k=43 ∨ k=44 ∨ k=45 ∨ k=46 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact shapeAt_0
  · exact shapeAt_1
  · exact shapeAt_2
  · exact shapeAt_3
  · exact shapeAt_4
  · exact shapeAt_5
  · exact shapeAt_6
  · exact shapeAt_7
  · exact shapeAt_8
  · exact shapeAt_9
  · exact shapeAt_10
  · exact shapeAt_11
  · exact shapeAt_12
  · exact shapeAt_13
  · exact shapeAt_14
  · exact shapeAt_15
  · exact shapeAt_16
  · exact shapeAt_17
  · exact shapeAt_18
  · exact shapeAt_19
  · exact shapeAt_20
  · exact shapeAt_21
  · exact shapeAt_22
  · exact shapeAt_23
  · exact shapeAt_24
  · exact shapeAt_25
  · exact shapeAt_26
  · exact h27
  · exact h28
  · exact shapeAt_29
  · exact h30
  · exact shapeAt_31
  · exact shapeAt_32
  · exact shapeAt_33
  · exact shapeAt_34
  · exact shapeAt_35
  · exact h36
  · exact shapeAt_37
  · exact shapeAt_38
  · exact shapeAt_39
  · exact shapeAt_40
  · exact h41
  · exact shapeAt_42
  · exact shapeAt_43
  · exact shapeAt_44
  · exact shapeAt_45
  · exact shapeAt_46

/-- No gap in the reduction: with the five additional parser shape proofs
and universal trace, the *original* biconditional is logically equivalent
to acceptance of every original member by the native scanner. -/
theorem section77_iff_scanner (h27 : ShapeAt 27) (h28 : ShapeAt 28) (h30 : ShapeAt 30)
    (h36 : ShapeAt 36) (h41 : ShapeAt 41) (ht : TraceAll) :
    Section77 ↔ ScannerComplete := by
  constructor
  · intro H input hm hw
    obtain ⟨docs,hp⟩ := (H input).mpr ⟨hm,hw⟩
    cases he : scan input with
    | error e => simp [parseYaml,parseYamlRaw,scanFiltered,he] at hp
    | ok tokens => exact ⟨tokens,rfl⟩
  · intro H input
    have hs : ∀ k, k < errorCtors → ScansAt k := by
      intro k hk i e he _ hm
      obtain ⟨tokens,htok⟩ := H i hm.1 hm.2
      rw [htok] at he; cases he
    exact parse_iff_grammar_of_gap input (iffGap_of_leaves hs shapeProps shapeBlocks
      (all_original_shape h27 h28 h30 h36 h41) ht input)

lemma scanner_iff_all_scans : ScannerComplete ↔ ∀ k, k < errorCtors → ScansAt k := by
  constructor
  · intro H k _ i e he _ hm
    obtain ⟨tokens,htok⟩ := H i hm.1 hm.2
    rw [htok] at he; cases he
  · intro H i hm hw
    cases he : scan i with
    | ok tokens => exact ⟨tokens,rfl⟩
    | error e => exact False.elim (H _ (ctorIdx_lt e) i e he rfl ⟨hm,hw⟩)


/-- Exact complement of the original 13 scanner payers, not a hand-adjusted
measure of helper declarations. -/
def remainingScans : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 32, 33, 34, 35, 36, 38, 40, 41, 42, 44, 45, 46]
def Remaining : Prop := ∀ k, k ∈ remainingScans → ScansAt k

theorem scanner_iff_remaining : ScannerComplete ↔ Remaining := by
  rw [scanner_iff_all_scans]
  constructor
  · intro H k hk
    exact H k (by simp [remainingScans,errorCtors] at hk ⊢; omega)
  · intro H k hk
    by_cases hr : k ∈ remainingScans
    · exact H k hr
    · have hcases : k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=13 ∨ k=15 ∨ k=27 ∨ k=28 ∨ k=29 ∨ k=31 ∨ k=37 ∨ k=39 ∨ k=43 := by
        simp [remainingScans,errorCtors] at hr hk; omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact scansAt_8
      · exact scansAt_9
      · exact scansAt_10
      · exact scansAt_11
      · exact scansAt_13
      · exact scansAt_15
      · exact scansAt_27
      · exact scansAt_28
      · exact scansAt_29
      · exact scansAt_31
      · exact scansAt_37
      · exact scansAt_39
      · exact scansAt_43

theorem scanner_failure_iff : ¬ ScannerComplete ↔
    ∃ input e, ExactSurfaceLanguage input ∧ TraceWellFormed input ∧ scan input = .error e := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    apply h
    intro i hm hw
    cases he : scan i with
    | error e => exact False.elim (hn ⟨i,e,hm,hw,he⟩)
    | ok ts => exact ⟨ts,rfl⟩
  · rintro ⟨i,e,hm,hw,he⟩ H
    obtain ⟨ts,hs⟩ := H i hm hw
    rw [he] at hs; cases hs

#print axioms scanner_iff_remaining
#print axioms scanner_failure_iff

#print axioms all_original_shape
#print axioms scanner_iff_all_scans
#print axioms section77_iff_scanner
end L4YAML.Tests.Guards.Section77Residual
