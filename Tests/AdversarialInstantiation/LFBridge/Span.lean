module

public import L4YAML.Proofs.Coupling.CouplingBridge
public import Init.Data.String.Lemmas
public import L4YAML.Proofs.Serialization.TraceOf.Leaves

@[expose] public section Blanket

set_option autoImplicit false

namespace L4YAML.SpanBridge
open L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.CouplingBridge

/-- Two splits of the same text, ordered by byte length, determine the exact
character segment between the splits. No ASCII assumption. -/
lemma between_prefixes (p q x y : List Char)
    (hs : p ++ x = q ++ y) (hord : listByteSize p ≤ listByteSize q) :
    ∃ mid, q = p ++ mid ∧ x = mid ++ y := by
  induction p generalizing q with
  | nil =>
    exact ⟨q, rfl, hs⟩
  | cons a ps ih =>
    cases q with
    | nil =>
      have hpos := Char.utf8Size_pos a
      simp only [listByteSize] at hord
      omega
    | cons b qs =>
      obtain ⟨hab, htail⟩ := List.cons.inj hs
      subst b
      simp only [listByteSize] at hord
      obtain ⟨mid, hm, ht⟩ := ih qs htail (by omega)
      exact ⟨mid, congrArg (List.cons a) hm, ht⟩

/-- Positions the scanner already relates to surface suffixes suffice to
recover their intermediate characters and that segment's UTF-8 byte length. -/
lemma between_corresponding {a b : ScannerState} {x y : SurfPos}
    (ha : ScannerSurfCorr a x) (hb : ScannerSurfCorr b y)
    (hin : a.input = b.input) (hord : a.offset ≤ b.offset) :
    ∃ mid, x.chars = mid ++ y.chars ∧
      b.offset = a.offset + listByteSize mid := by
  obtain ⟨p, hp, hpa⟩ := ha.input_prefix
  obtain ⟨q, hq, hqb⟩ := hb.input_prefix
  rw [← hpa, ← hqb] at hord
  have hs : p ++ x.chars = q ++ y.chars := hp.symm.trans ((congrArg String.toList hin).trans hq)
  obtain ⟨mid, hm, ht⟩ := between_prefixes p q x.chars y.chars hs hord
  exact ⟨mid, ht, by rw [← hqb, ← hpa, hm, listByteSize_append]⟩


/-- The byte interval actually measured by the checker encodes exactly the
character segment seen by the proof, including multibyte characters. -/
lemma byteSlice_between {a b : ScannerState} {x y : SurfPos}
    (ha : ScannerSurfCorr a x) (hb : ScannerSurfCorr b y)
    (hin : a.input = b.input) (hord : a.offset ≤ b.offset) :
    ∃ mid, x.chars = mid ++ y.chars ∧
      a.input.toByteArray.extract a.offset b.offset = (String.ofList mid).toByteArray := by
  obtain ⟨p, hp, hpa⟩ := ha.input_prefix
  obtain ⟨q, hq, hqb⟩ := hb.input_prefix
  rw [← hpa, ← hqb] at hord
  have hs : p ++ x.chars = q ++ y.chars := hp.symm.trans ((congrArg String.toList hin).trans hq)
  obtain ⟨mid, hm, ht⟩ := between_prefixes p q x.chars y.chars hs hord
  refine ⟨mid, ht, ?_⟩
  have hsrc : a.input = String.ofList p ++ (String.ofList mid ++ String.ofList y.chars) := by
    calc
      a.input = String.ofList a.input.toList := String.ofList_toList.symm
      _ = _ := by rw [hp, ht, String.ofList_append, String.ofList_append]
  have hpBytes : (String.ofList p).toByteArray.size = listByteSize p := by
    rw [String.size_toByteArray, utf8ByteSize_eq_listByteSize]; simp
  have hmBytes : (String.ofList mid).toByteArray.size = listByteSize mid := by
    rw [String.size_toByteArray, utf8ByteSize_eq_listByteSize]; simp
  rw [hsrc, String.toByteArray_append, String.toByteArray_append, ← hpa, ← hqb,
      hm, listByteSize_append, ← hpBytes, ← hmBytes]
  rw [show ((String.ofList p).toByteArray ++
      ((String.ofList mid).toByteArray ++ (String.ofList y.chars).toByteArray)).extract
      (String.ofList p).toByteArray.size
      ((String.ofList p).toByteArray.size + (String.ofList mid).toByteArray.size) =
      ((String.ofList mid).toByteArray ++ (String.ofList y.chars).toByteArray).extract
      0 (String.ofList mid).toByteArray.size from by
        simpa only [Nat.add_zero] using
          (ByteArray.extract_append_size_add (a := (String.ofList p).toByteArray)
            (b := (String.ofList mid).toByteArray ++ (String.ofList y.chars).toByteArray)
            (i := 0) (j := (String.ofList mid).toByteArray.size))]
  exact ByteArray.extract_append_eq_left rfl


/-- The decoded source interval used by test instruments. -/
def textBetween (inp : String) (start stop : Nat) : List Char :=
  (String.fromUTF8! (inp.toUTF8.extract start stop)).toList

lemma fromUTF8Bang_roundtrip (s : String) : String.fromUTF8! s.toByteArray = s := by
  unfold String.fromUTF8!
  rw [dite_eq_left s.isValidUTF8]
  apply String.toByteArray_inj.mp
  rfl

lemma textBetween_corresponds {a b : ScannerState} {x y : SurfPos}
    (ha : ScannerSurfCorr a x) (hb : ScannerSurfCorr b y)
    (hin : a.input = b.input) (hord : a.offset ≤ b.offset) :
    x.chars = textBetween a.input a.offset b.offset ++ y.chars := by
  obtain ⟨mid, hm, hbytes⟩ := byteSlice_between ha hb hin hord
  unfold textBetween
  rw [String.toUTF8_eq_toByteArray, hbytes, fromUTF8Bang_roundtrip, String.toList_ofList]
  exact hm

/-- Scanner offsets are ordered when the corresponding grammar states are
ordered by suffix, even if their columns wrap to a new line. -/
lemma offset_le_of_suffix {a b : ScannerState} {x y : SurfPos}
    (ha : ScannerSurfCorr a x) (hb : ScannerSurfCorr b y)
    (hin : a.input = b.input) (h : y.chars <:+ x.chars) :
    a.offset ≤ b.offset := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨p, hp, hpa⟩ := ha.input_prefix
  obtain ⟨q, hq, hqb⟩ := hb.input_prefix
  have he : listByteSize (p ++ x.chars) = listByteSize (q ++ y.chars) :=
    congrArg listByteSize (hp.symm.trans ((congrArg String.toList hin).trans hq))
  rw [← hm, listByteSize_append, listByteSize_append, listByteSize_append] at he
  omega

/-- Second consumer: annotated lexical leaves read exactly the same text
the byte-level instrument cuts. -/
lemma textBetween_eq_surfaceSpan {a b : ScannerState} {x y : SurfPos}
    (ha : ScannerSurfCorr a x) (hb : ScannerSurfCorr b y)
    (hin : a.input = b.input) (hord : a.offset ≤ b.offset) :
    textBetween a.input a.offset b.offset = L4YAML.Proofs.Serialization.TraceOf.span x y := by
  have h := textBetween_corresponds ha hb hin hord
  unfold L4YAML.Proofs.Serialization.TraceOf.span
  rw [h]
  simp

#print axioms between_prefixes
#print axioms between_corresponding
#print axioms byteSlice_between
#print axioms textBetween_corresponds
end L4YAML.SpanBridge

end Blanket
