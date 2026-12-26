import TabPreprocessFrontier
import GrammarLineStamp
import StreamTabSites

open L4YAML.Tests.Guards.GrammarFloorInterior (collection_depth)
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.IffGapCensus L4YAML.Tests.Guards.Section77Residual
open L4YAML.Tests.Guards.GrammarLayoutStreamRun L4YAML.Tests.Guards.GrammarLayoutStreamPlan
open L4YAML.Tests.Guards.GrammarLayoutBodyRun L4YAML.Tests.Guards.GrammarLayoutSchedule
open L4YAML.Tests.Guards.GrammarLayoutScheduleNative
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant L4YAML.Tests.Guards.GrammarBlockOwnerLicense
open L4YAML.Tests.Guards.GrammarEntryOrigin L4YAML.Tests.Guards.GrammarBlockCustody
open L4YAML.Tests.Guards.GrammarLayoutKeyProgram L4YAML.Tests.Guards.GrammarLicensedKeyExec
open L4YAML.Tests.Guards.GrammarBlockKeySource L4YAML.Tests.Guards.GrammarBlockKeyOrigin
open L4YAML.Tests.Guards.GrammarAtomicBoundary L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarPreprocessTab
open L4YAML.Tests.Guards.TabPreprocessFrontier
open L4YAML.Tests.Guards.StreamSites

namespace L4YAML.Tests.Guards.ConsequenceFinalSeven

/-- Only these source-backed cuts can still carry a non-flow tab refusal.
This is a necessary cover of the residual sites, not a claim that all four
cuts are independently necessary or that any original member is refused. -/
inductive BlockTabCut (i : String) (s : ScannerState) : Prop where
  | streamBoundary {ready q f} : RStreamBoundary i s ready q → RStreamPlan ready q f →
      f.chars=[] → BlockTabCut i s
  | bodyEnd {b e} : AtBoundary i s (RootEnv b) e → BlockTabCut i s
  | rootProductive {A B m n q r} : AtBoundary i s A q → SProductive i A B m n q r →
      SourceEnv i A → NativeFloor s=0 → BlockTabCut i s
  | key {A key q colon} : AtBoundary i s A q → KeyMode s key q →
      LineSpan key q → KeyProgram q colon → BlockTabCut i s

theorem bad_block_tab_cut {i : String} {s : ScannerState} (hm : Member i)
    (path : ScanPrefix i s) (hf : s.inFlow=false) {l c : Nat}
    (he : scanNextToken_preprocess s=.error (.tabInIndentation l c)) :
    BlockTabCut i s := by
  cases stream_cursor hm path with
  | boundary hb hp hdone => exact .streamBoundary hb hp hdone
  | body hdoc hpos hinside hcur ht hend hsub =>
    cases hcur with
    | block hb hphase hlin _ hinput henv =>
      cases next_scheduled hlin hb hphase hinput henv with
      | inl hd => exact .bodyEnd hd.1
      | inr hp =>
        obtain ⟨C,D,k,n,a,r,hba,hpa,hprod,hsrc,henv,hrest⟩ := hp
        exact .rootProductive hba hprod henv
          (productive_bad_tab_frontier path hba hprod henv he)
    | flow hcut _ _ _ _ _ =>
      have h := collection_depth path hcut
      simp [ScannerState.inFlow] at hf
      omega
    | key hk hc hl hb hmode hline hprog ht hhash hsrc henv hor =>
      exact .key hb hmode hline hprog
    | keyFlow hk hc hl hcut _ _ _ _ _ _ _ _ _ _ =>
      have h := collection_depth path hcut
      simp [ScannerState.inFlow] at hf
      omega

/-- The source-phase proof need only cover the cuts left by actual stream
induction. The converse is exact since the restricted domain is contained
in the original reached-member domain. -/
def CutTabSafe : Prop :=
  ∀ i s, Member i → ScanPrefix i s → s.inFlow=false → BlockTabCut i s →
    ∀ l c, scanNextToken_preprocess s≠.error (.tabInIndentation l c)

theorem exact_cut_tab : BlockPreprocessSafe ↔ CutTabSafe := by
  constructor
  · intro h i s hm path hf _ l c
    exact h i s hm path hf l c
  · intro h i s hm path hf l c he
    exact h i s hm path hf (bad_block_tab_cut hm path hf he) l c he

/-- A necessary AND sufficient residual, with every existing native and
EOF obligation kept rather than replaced by a bounded observation.
The two local-guard pairs are proof obligations, not assumed invariants. -/
theorem exact_consequence_frontier :
    Section77 ↔ CutTabSafe ∧ LineHistory ∧
      (StreamCensus.LocalGuard 30 ∧ StreamCensus.LocalGuard 36) ∧
      (StreamCensus.LocalGuard 19 ∧ StreamCensus.LocalGuard 41) := by
  rw [exact_history]
  constructor
  · rintro ⟨hl,hr⟩
    exact ⟨exact_cut_tab.mp (exact_block_preprocess.mp (hr 0 (by decide))), hl,
      ⟨(StreamCensus.each 30).mp (hr 30 (by decide)),
        (StreamCensus.each 36).mp (hr 36 (by decide))⟩,
      ⟨(StreamCensus.each 19).mp (hr 19 (by decide)),
        (StreamCensus.each 41).mp (hr 41 (by decide))⟩⟩
  · rintro ⟨ht,hl,⟨h30,h36⟩,⟨h19,h41⟩⟩
    refine ⟨hl,?_⟩
    intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl
    · exact exact_block_preprocess.mpr (exact_cut_tab.mpr ht)
    · exact (StreamCensus.each 19).mpr h19
    · exact (StreamCensus.each 30).mpr h30
    · exact (StreamCensus.each 36).mpr h36
    · exact (StreamCensus.each 41).mpr h41

#print axioms bad_block_tab_cut
#print axioms exact_cut_tab
#print axioms exact_consequence_frontier
end L4YAML.Tests.Guards.ConsequenceFinalSeven
