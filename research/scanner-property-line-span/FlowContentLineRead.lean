module
public import PropertyLineRead
public import PlainLineRead
@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.Serialization.TraceOf.LineSpan
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.CouplingBridge

/-- Actual flow-context content dispatch produces its complete read relation.
    Block scalars are excluded by the dispatcher's own successful-flow guard;
    all legal content kinds consume the real derived leaf readers. -/
lemma flow_content_read {sc ending : ScannerState} {sp : SurfPos} {c : Char}
    (corr : ScannerSurfCorr sc sp) (peek : sc.peek? = some c) (flow : sc.inFlow = true)
    (ok : scanNextToken_dispatchContent sc c = .ok ending) :
    ∃ finish, ScannerSurfCorr ending finish ∧ LineRead sp finish sc.line ending.line := by
  unfold scanNextToken_dispatchContent at ok
  simp only [bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · split at ok
    · simp at ok
    · generalize anchorOk : scanAnchorOrAlias sc true = result at ok
      cases result with
      | error err => cases ok
      | ok kept =>
        cases ok
        obtain ⟨finish,atEnd,read⟩ := anchor_alias_read corr true anchorOk
        exact ⟨finish,⟨atEnd.chars_from,atEnd.col_eq,atEnd.end_eq,atEnd.input_prefix,atEnd.indent_cols_nonneg⟩,read⟩
  · split at ok
    · split at ok
      · simp at ok
      · split at ok
        · simp at ok
        · exact anchor_alias_read corr false (aliasArm_scan_ok ok)
    · split at ok
      · split at ok
        · simp at ok
        · generalize tagOk : scanTag sc = result at ok
          cases result with
          | error err => cases ok
          | ok kept =>
            cases ok
            exact tag_read corr tagOk
      · split at ok
        · cases ok
        · split at ok
          · rename_i isDouble
            have character : c = '"' := by simpa using isDouble
            have quotePeek : sc.peek? = some '"' := by simpa [character] using peek
            split at ok
            · simp at ok
            · have resultEq := Except.ok.inj ok
              subst resultEq
              obtain ⟨finish,atEnd,read⟩ := double_read corr quotePeek ‹_›
              split
              · exact ⟨finish,⟨atEnd.chars_from,atEnd.col_eq,atEnd.end_eq,atEnd.input_prefix,atEnd.indent_cols_nonneg⟩,read⟩
              · exact ⟨finish,atEnd,read⟩
          · split at ok
            · rename_i isSingle
              have character : c = '\'' := by simpa using isSingle
              have quotePeek : sc.peek? = some '\'' := by simpa [character] using peek
              split at ok
              · simp at ok
              · have resultEq := Except.ok.inj ok
                subst resultEq
                obtain ⟨finish,atEnd,read⟩ := single_read corr quotePeek ‹_›
                split
                · exact ⟨finish,⟨atEnd.chars_from,atEnd.col_eq,atEnd.end_eq,atEnd.input_prefix,atEnd.indent_cols_nonneg⟩,read⟩
                · exact ⟨finish,atEnd,read⟩
            · split at ok
              · exact plain_read corr ok
              · simp at ok
end L4YAML.Proofs.Serialization.TraceOf.LineSpan
end
