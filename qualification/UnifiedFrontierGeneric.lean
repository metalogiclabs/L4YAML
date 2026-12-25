import Tests.Guards.Proofs.IffGapCensus
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.Serialization.ScannerShape
open L4YAML.Tests.Guards.IffGapCensus
namespace L4YAML.Tests.Guards.UnifiedFrontier
set_option maxHeartbeats 3000000

def scansOpen : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 32, 33, 34, 35, 36, 38, 40, 41, 42, 44, 45, 46]
lemma scans_from_open (h : ∀ k, k ∈ scansOpen → ScansAt k) :
    ∀ k, k < errorCtors → ScansAt k := by
  intro k hk
  unfold errorCtors at hk
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 ∨ k = 35 ∨ k = 36 ∨ k = 37 ∨ k = 38 ∨ k = 39 ∨ k = 40 ∨ k = 41 ∨ k = 42 ∨ k = 43 ∨ k = 44 ∨ k = 45 ∨ k = 46 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact scansAt_8
    | exact scansAt_9
    | exact scansAt_10
    | exact scansAt_11
    | exact scansAt_13
    | exact scansAt_15
    | exact scansAt_27
    | exact scansAt_28
    | exact scansAt_29
    | exact scansAt_31
    | exact scansAt_37
    | exact scansAt_39
    | exact scansAt_43
    | exact h _ (by decide)

def shapeOpen : List Nat := [27, 30, 36]
lemma shape_from_open (h : ∀ k, k ∈ shapeOpen → ShapeAt k) :
    ∀ k, k < errorCtors → ShapeAt k := by
  intro k hk
  unfold errorCtors at hk
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 ∨ k = 33 ∨ k = 34 ∨ k = 35 ∨ k = 36 ∨ k = 37 ∨ k = 38 ∨ k = 39 ∨ k = 40 ∨ k = 41 ∨ k = 42 ∨ k = 43 ∨ k = 44 ∨ k = 45 ∨ k = 46 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact shapeAt_0
    | exact shapeAt_1
    | exact shapeAt_2
    | exact shapeAt_3
    | exact shapeAt_4
    | exact shapeAt_5
    | exact shapeAt_6
    | exact shapeAt_7
    | exact shapeAt_8
    | exact shapeAt_9
    | exact shapeAt_10
    | exact shapeAt_11
    | exact shapeAt_12
    | exact shapeAt_13
    | exact shapeAt_14
    | exact shapeAt_15
    | exact shapeAt_16
    | exact shapeAt_17
    | exact shapeAt_18
    | exact shapeAt_19
    | exact shapeAt_20
    | exact shapeAt_21
    | exact shapeAt_22
    | exact shapeAt_23
    | exact shapeAt_24
    | exact shapeAt_25
    | exact shapeAt_26
    | exact shapeAt_28
    | exact shapeAt_29
    | exact shapeAt_31
    | exact shapeAt_32
    | exact shapeAt_33
    | exact shapeAt_34
    | exact shapeAt_35
    | exact shapeAt_37
    | exact shapeAt_38
    | exact shapeAt_39
    | exact shapeAt_40
    | exact shapeAt_41
    | exact shapeAt_42
    | exact shapeAt_43
    | exact shapeAt_44
    | exact shapeAt_45
    | exact shapeAt_46
    | exact h _ (by decide)

#guard scansOpen.length = 34
#guard shapeOpen = [27,30,36]
#guard scansOpen.length + shapeOpen.length = 37

/-- The accepted-to-language direction uses the trace leg alone. -/
lemma forward_of_trace (ht : TraceAll) (input : String) :
    (∃ docs, parseYaml input = .ok docs) → ExactSurfaceLanguage input ∧ TraceWellFormed input := by
  rintro ⟨docs,h⟩
  cases h_scan : scan input with
  | error e => simp [parseYaml,parseYamlRaw,scanFiltered,h_scan] at h
  | ok tokens =>
    have h_filt : scanFiltered input = .ok (tokens.filter fun t => t.val != .placeholder) := by
      simp [scanFiltered,h_scan]
    cases h_ps : parseStream (tokens.filter fun t => t.val != .placeholder) with
    | error e => simp [parseYaml,parseYamlRaw,h_filt,h_ps] at h
    | ok raw =>
      obtain ⟨B,BF,gt⟩ := ht input tokens h_scan (.inl ⟨docs,h⟩)
      have h_tr := scan_trace_of_gap input tokens gt h_scan
      have h_state : SerializationWellFormed (tokenEvents tokens) := by
        rw [← tokenEvents_filter_placeholder,serializationWellFormed_iff_check]
        exact scanFiltered_parseStream_ok_checkFrom_full input _ raw h_filt h_ps
      exact ⟨⟨_,h_tr⟩,verdict_of_trace h_tr h_state⟩

/-- The exact remaining 37 leaf obligations suffice, once the trace is paid. -/
lemma iff_from_open (ht : TraceAll) (hs : ∀ k, k ∈ scansOpen → ScansAt k)
    (hp : ∀ k, k ∈ shapeOpen → ShapeAt k) (input : String) :
    (∃ docs, parseYaml input = .ok docs) ↔ ExactSurfaceLanguage input ∧ TraceWellFormed input :=
  parse_iff_grammar_of_gap input
    (iffGap_of_leaves (scans_from_open hs) shapeProps shapeBlocks (shape_from_open hp) ht input)

end L4YAML.Tests.Guards.UnifiedFrontier
