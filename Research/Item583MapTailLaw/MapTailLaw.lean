import L4YAML.Proofs.Production.StreamAccum

/-!
Item 583: mapping-top continuation is a derived face of an aligned, covered
resume stack. The theorem is deliberately conditional on the actual top width:
a coverage floor above a landing or a different top does not pay this face.
No assumption on RegisterWitness.markedCols occurs.
-/
set_option autoImplicit false

namespace L4YAML.Proofs.StreamAccum.Item583

open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.IndentStackCover (FrameLevel)

/-- A tail at the maximal named mapping width advances the same frame stack.
    No lower continuation is prematurely consumed. -/
theorem advanceMaxMapTail {P : SurfPos → Prop} {ks : List FrameLevel}
    {n : Nat} {sp sp' : SurfPos}
    (frames : ResumeFrames P ks sp)
    (bound : ∀ fr ∈ ks, fr.width ≤ n)
    (member : FrameLevel.map n ∈ ks)
    (tail : SCompactMapTail n sp sp') : ResumeFrames P ks sp' := by
  cases frames with
  | bottom _ _ => exact (List.not_mem_nil member).elim
  | level k ks sp hle cont =>
    have hkn : k ≤ n := bound (FrameLevel.map k) (by simp)
    have hnk : n ≤ k := by
      rcases List.mem_cons.mp member with he | hm
      · exact Nat.le_of_eq (FrameLevel.map_inj.mp he)
      · exact hle (FrameLevel.map n) hm
    have he : k = n := Nat.le_antisymm hkn hnk
    subst k
    exact ResumeFrames.level n ks sp' hle
      (fun sp_end h_tail => cont sp_end (compactMapTail_append tail h_tail))

/-- Actual mapping-top membership from the physical scanner and a usable
    cover. Unlike marked-key coverage, this reads the indentation stack. -/
theorem coveredMappingTop {s : ScannerState} {ks : List FrameLevel}
    {lo n : Nat}
    (cover : IndentStackCover.Covered lo ks s)
    (floor : lo ≤ n)
    (align : s.currentIndent = (n : Int))
    (top : ∃ e, s.indents.back? = some e ∧ e.isSequence = false) :
    FrameLevel.map n ∈ ks := by
  obtain ⟨e, he, hm⟩ := top
  have hcol : e.column = (n : Int) := by
    unfold ScannerState.currentIndent at align
    rw [he] at align
    exact align
  have hmem : e ∈ s.indents :=
    Array.mem_of_getElem? (by rw [← Array.back?_eq_getElem?]; exact he)
  have hlo : (lo : Int) ≤ e.column := by
    rw [hcol]
    exact Int.ofNat_le.mpr floor
  have h := cover e hmem hm hlo
  rwa [hcol, Int.toNat_natCast] at h

/-- The same law for completed and awaited sequence entries, parameterized
    by the actual entry evidence, not the syntax of its producer. -/
theorem mappingTopFace {P Entry : SurfPos → Prop} {s : ScannerState}
    {ks : List FrameLevel} {n : Nat}
    (bound : ∀ fr ∈ ks, fr.width ≤ n)
    (cover : ∃ lo : Nat, IndentStackCover.Floor lo n ks ∧
      IndentStackCover.Covered lo ks s)
    (align : s.currentIndent = (n : Int))
    (closeF : ∀ sp_mid : SurfPos, Entry sp_mid →
      ∀ sp_end : SurfPos, SCompactSeqTail n sp_mid sp_end →
      ResumeFrames P ks sp_end) :
    (∃ e, s.indents.back? = some e ∧ e.isSequence = false) →
    ∀ sp_mid : SurfPos, Entry sp_mid →
    ∀ sp_end : SurfPos, SCompactSeqTail n sp_mid sp_end →
    ∀ sp_fin : SurfPos, SCompactMapTail n sp_end sp_fin →
      ResumeFrames P ks sp_fin := by
  intro top sp_mid entry sp_end seqTail sp_fin mapTail
  obtain ⟨lo, hf, hc⟩ := cover
  exact advanceMaxMapTail (closeF sp_mid entry sp_end seqTail) bound
    (coveredMappingTop hc hf.1 align top) mapTail

-- Compile both real carrier shapes, not just an abstract test.
example {sp_start sp_scan : SurfPos} {s : ScannerState}
    {ks : List FrameLevel} {n : Nat}
    (bound : ∀ fr ∈ ks, fr.width ≤ n)
    (cover : ∃ lo : Nat, IndentStackCover.Floor lo n ks ∧
      IndentStackCover.Covered lo ks s)
    (align : s.currentIndent = (n : Int))
    (closeF : ∀ sp_mid : SurfPos, SBlockIndented n .blockIn sp_scan sp_mid →
      ∀ sp_end : SurfPos, SCompactSeqTail n sp_mid sp_end →
      ResumeFrames (SLYamlStream sp_start) ks sp_end) :
    (∃ e, s.indents.back? = some e ∧ e.isSequence = false) →
    ∀ sp_mid : SurfPos, SBlockIndented n .blockIn sp_scan sp_mid →
    ∀ sp_end : SurfPos, SCompactSeqTail n sp_mid sp_end →
    ∀ sp_fin : SurfPos, SCompactMapTail n sp_end sp_fin →
      ResumeFrames (SLYamlStream sp_start) ks sp_fin :=
  mappingTopFace bound cover align closeF

example {sp_start sp_gram : SurfPos} {s : ScannerState}
    {ks : List FrameLevel} {n : Nat}
    (bound : ∀ fr ∈ ks, fr.width ≤ n)
    (cover : ∃ lo : Nat, IndentStackCover.Floor lo n ks ∧
      IndentStackCover.Covered lo ks s)
    (align : s.currentIndent = (n : Int))
    (closeF : ∀ sp_mid : SurfPos, SSLComments sp_gram sp_mid →
      ∀ sp_end : SurfPos, SCompactSeqTail n sp_mid sp_end →
      ResumeFrames (SLYamlStream sp_start) ks sp_end) :
    (∃ e, s.indents.back? = some e ∧ e.isSequence = false) →
    ∀ sp_mid : SurfPos, SSLComments sp_gram sp_mid →
    ∀ sp_end : SurfPos, SCompactSeqTail n sp_mid sp_end →
    ∀ sp_fin : SurfPos, SCompactMapTail n sp_end sp_fin →
      ResumeFrames (SLYamlStream sp_start) ks sp_fin :=
  mappingTopFace bound cover align closeF

#print axioms advanceMaxMapTail
#print axioms coveredMappingTop
#print axioms mappingTopFace

end L4YAML.Proofs.StreamAccum.Item583
