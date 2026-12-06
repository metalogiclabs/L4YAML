module
public import R2Retained

@[expose] public section
set_option autoImplicit false
namespace L4YAML.Proofs.StreamAccum.PointerRoute
open L4YAML.Surface

/- Candidate lineage: source-path preservation at the actual colon ->
   original ancestor continuation -> R2 producer -> scan_trace_of_gap (7.7).
   This private module does not claim that the scanner fold yet maintains paths. -/

lemma Steps.columns_below {p ns k ctx last ls n key}
    (path : Steps p ns k ctx last ls n key) :
    ∀ x ∈ ls, x ≤ k → x ∈ ns := by
  induction path with
  | stop => exact fun _ member _ => member
  | dash _ _ _ _ ih => exact fun x member small => ih x member (by omega)
  | question _ _ _ ih =>
    intro x member small
    have inParent := ih x member (by omega)
    exact (List.mem_cons.mp inParent).resolve_left (by omega)
  | explicitValue _ _ _ _ _ _ ih => exact fun x member small => ih x member (by omega)
  | landedValue _ _ _ _ _ _ _ _ ih => exact fun x member small => ih x member (by omega)
  | landedQuestion _ _ _ _ _ ih =>
    intro x member small
    have inParent := ih x member (by omega)
    exact (List.mem_cons.mp inParent).resolve_left (by omega)
  | landedEntry _ _ _ _ _ _ ih => exact fun x member small => ih x member (by omega)
  | landed _ _ _ _ _ _ ih => exact fun x member small => ih x member (by omega)
  | sibling _ _ _ _ _ ih => exact ih

/-- Spend the original question at a column introduced by this path. Inner
syntax is folded into that question's key; the actual colon opens its value.
Every strictly older column in the final path is retained. -/
lemma Steps.switchQuestion {p ns k ctx last ls n key}
    (path : Steps p ns k ctx last ls n key) :
    ∀ {selected line colon value}, Fill n last line key →
      SIndent selected line colon → GLit ':' colon value →
      selected ∈ ls → selected ∉ ns →
      ∃ cols, Steps p ns k ctx value cols selected true ∧
        ∀ x ∈ ls, x < selected → x ∈ cols := by
  induction path with
  | stop =>
    intro selected line colon value filled ind token member fresh
    exact (fresh member).elim
  | dash ind tok safe _ ih =>
    intro selected line colon value filled ci ct member fresh
    obtain ⟨cols, next, cover⟩ := ih filled ci ct member fresh
    exact ⟨cols, .dash ind tok safe next, cover⟩
  | @question p q after ns k ctx m last ls n key ind tok rest ih =>
    intro selected line colon value filled ci ct member fresh
    by_cases same : selected = k+1+m
    · subst selected
      refine ⟨ns, .explicitValue ind tok (EnclosingReturn.fillBack rest filled) ci ct .stop, ?_⟩
      intro x hx small
      have inParent := rest.columns_below x hx (Nat.le_of_lt small)
      exact (List.mem_cons.mp inParent).resolve_left (Nat.ne_of_lt small)
    · obtain ⟨cols, next, cover⟩ := ih filled ci ct member
        (fun hx => (List.mem_cons.mp hx).elim same fresh)
      exact ⟨cols, .question ind tok next, cover⟩
  | explicitValue ind tok key ci ct _ ih =>
    intro selected line colon value filled vi vt member fresh
    obtain ⟨cols, next, cover⟩ := ih filled vi vt member fresh
    exact ⟨cols, .explicitValue ind tok key ci ct next, cover⟩
  | landedValue fits ws ind tok key ci ct _ ih =>
    intro selected line colon value filled vi vt member fresh
    obtain ⟨cols, next, cover⟩ := ih filled vi vt member fresh
    exact ⟨cols, .landedValue fits ws ind tok key ci ct next, cover⟩
  | @landedQuestion p line q after ns k ctx w last ls n key fits ws ind tok rest ih =>
    intro selected ending colon value filled ci ct member fresh
    by_cases same : selected = w
    · subst selected
      refine ⟨ns, .landedValue fits ws ind tok (EnclosingReturn.fillBack rest filled) ci ct .stop, ?_⟩
      intro x hx small
      have inParent := rest.columns_below x hx (Nat.le_of_lt small)
      exact (List.mem_cons.mp inParent).resolve_left (Nat.ne_of_lt small)
    · obtain ⟨cols, next, cover⟩ := ih filled ci ct member
        (fun hx => (List.mem_cons.mp hx).elim same fresh)
      exact ⟨cols, .landedQuestion fits ws ind tok next, cover⟩
  | landedEntry fits ws ind tok safe _ ih =>
    intro selected line colon value filled ci ct member fresh
    obtain ⟨cols, next, cover⟩ := ih filled ci ct member fresh
    exact ⟨cols, .landedEntry fits ws ind tok safe next, cover⟩
  | landed fits ws ind tok safe _ ih =>
    intro selected line colon value filled ci ct member fresh
    obtain ⟨cols, next, cover⟩ := ih filled ci ct member fresh
    exact ⟨cols, .landed fits ws ind tok safe next, cover⟩
  | sibling previous ind tok safe _ ih =>
    intro selected line colon value filled ci ct member fresh
    obtain ⟨cols, next, cover⟩ := ih filled ci ct member fresh
    exact ⟨cols, .sibling previous ind tok safe next, cover⟩

/-- Locate the original key slot instead of reconstructing it from a closed
stream route. The two paths retain the source syntax on both sides. -/
lemma Steps.focusQuestion {p ns k ctx last ls n key}
    (path : Steps p ns k ctx last ls n key) :
    ∀ selected, selected ∈ ls → selected ∉ ns →
      ∃ slot cols, Steps p ns k ctx slot (selected::cols) selected true ∧
        Steps slot (selected::cols) selected true last ls n key ∧
        ∀ x ∈ ls, x < selected → x ∈ cols := by
  induction path with
  | stop => intro selected member fresh; exact (fresh member).elim
  | dash ind tok safe _ ih =>
    intro selected member fresh
    obtain ⟨slot, cols, before, after, cover⟩ := ih selected member fresh
    exact ⟨slot,cols,.dash ind tok safe before,after,cover⟩
  | @question p q after ns k ctx m last ls n key ind tok rest ih =>
    intro selected member fresh
    by_cases same : selected = k+1+m
    · subst selected
      refine ⟨after,ns,.question ind tok .stop,rest,?_⟩
      intro x hx small
      exact (List.mem_cons.mp (rest.columns_below x hx (Nat.le_of_lt small))).resolve_left
        (Nat.ne_of_lt small)
    · obtain ⟨slot,cols,before,after,cover⟩ := ih selected member
        (fun hx => (List.mem_cons.mp hx).elim same fresh)
      exact ⟨slot,cols,.question ind tok before,after,cover⟩
  | explicitValue ind tok node ci ct _ ih =>
    intro selected member fresh
    obtain ⟨slot,cols,before,after,cover⟩ := ih selected member fresh
    exact ⟨slot,cols,.explicitValue ind tok node ci ct before,after,cover⟩
  | landedValue fits ws ind tok node ci ct _ ih =>
    intro selected member fresh
    obtain ⟨slot,cols,before,after,cover⟩ := ih selected member fresh
    exact ⟨slot,cols,.landedValue fits ws ind tok node ci ct before,after,cover⟩
  | @landedQuestion p line q after ns k ctx w last ls n key fits ws ind tok rest ih =>
    intro selected member fresh
    by_cases same : selected = w
    · subst selected
      refine ⟨after,ns,.landedQuestion fits ws ind tok .stop,rest,?_⟩
      intro x hx small
      exact (List.mem_cons.mp (rest.columns_below x hx (Nat.le_of_lt small))).resolve_left
        (Nat.ne_of_lt small)
    · obtain ⟨slot,cols,before,after,cover⟩ := ih selected member
        (fun hx => (List.mem_cons.mp hx).elim same fresh)
      exact ⟨slot,cols,.landedQuestion fits ws ind tok before,after,cover⟩
  | landedEntry fits ws ind tok safe _ ih =>
    intro selected member fresh
    obtain ⟨slot,cols,before,after,cover⟩ := ih selected member fresh
    exact ⟨slot,cols,.landedEntry fits ws ind tok safe before,after,cover⟩
  | landed fits ws ind tok safe _ ih =>
    intro selected member fresh
    obtain ⟨slot,cols,before,after,cover⟩ := ih selected member fresh
    exact ⟨slot,cols,.landed fits ws ind tok safe before,after,cover⟩
  | sibling previous ind tok safe _ ih =>
    intro selected member fresh
    obtain ⟨slot,cols,before,after,cover⟩ := ih selected member fresh
    exact ⟨slot,cols,.sibling previous ind tok safe before,after,cover⟩

/-- A retained source path and its actual completed content recover the
original key certificate even after deeper questions and sequence items.
The mark bound is supplied at the consuming colon, after preprocessing. -/
lemma DocumentSlot.rewindKey {start last gram sc n mode selected}
    (source : DocumentSlot start last sc n mode)
    (marked : selected ∈ L4YAML.Proofs.RegisterWitness.markedCols sc)
    (bound : ∀ x ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, x ≤ selected)
    (completed : ∀ e, SSLComments gram e → Fill n last e mode) :
    DocumentKey start gram sc selected := by
  obtain ⟨first,initial,width,firstMode,cols,opening,path,cover⟩ := source
  by_cases initialMark : selected ∈ initial
  · cases opening with
    | question head ind tok =>
      simp only [List.mem_singleton] at initialMark
      subst selected
      refine ⟨first,?_,marked,fun e ws => EnclosingReturn.fillBack path (completed e ws)⟩
      apply Or.inl
      refine ⟨first,_,_,_,_,.question head ind tok,.stop,?_⟩
      intro x hx
      exact path.columns_below x (cover x hx) (bound x hx)
    | markedQuestion origin inside ws ind tok =>
      simp only [List.mem_singleton] at initialMark
      subst selected
      refine ⟨first,?_,marked,fun e comments => EnclosingReturn.fillBack path (completed e comments)⟩
      apply Or.inl
      refine ⟨first,_,_,_,_,.markedQuestion origin inside ws ind tok,.stop,?_⟩
      intro x hx
      exact path.columns_below x (cover x hx) (bound x hx)
    | fresh _ => exact (List.not_mem_nil initialMark).elim
    | sequence _ _ _ _ _ => exact (List.not_mem_nil initialMark).elim
    | markedSequence _ _ _ _ _ _ => exact (List.not_mem_nil initialMark).elim
    | mappingValue _ _ _ _ _ _ _ _ _ => exact (List.not_mem_nil initialMark).elim
  · obtain ⟨slot,older,before,after,olderCover⟩ := path.focusQuestion selected (cover selected marked) initialMark
    refine ⟨slot,?_,marked,fun e ws => EnclosingReturn.fillBack after (completed e ws)⟩
    apply Or.inl
    refine ⟨first,initial,width,firstMode,selected::older,opening,before,?_⟩
    intro x hx
    by_cases same : x = selected
    · exact List.mem_cons.mpr (Or.inl same)
    · exact List.mem_cons.mpr (Or.inr (olderCover x (cover x hx) (by have := bound x hx; omega)))

/-- Full entry and mapping-tail payment from the original retained key.
This supplies the ancestor continuation, not merely the own-column close. -/
lemma DocumentKey.ancestorReturn {start gram sc width line colon value}
    (origin : DocumentKey start gram sc width)
    (comments : SSLComments gram line) (ind : SIndent width line colon)
    (token : GLit ':' colon value) :
    ∀ x ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, x < width →
      ∀ v, SBlockIndented width .blockOut value v →
      ∀ e, SCompactMapTail width v e → ExplValueLine start x e := by
  obtain ⟨q,slot,question,key,close,ancestors⟩ := origin.owner
  intro x member older v node e tail
  exact ancestors x member older v
    (.explicit _ _ _ _ _ _ _ question (key line comments) ind token node) e tail

/-- The source-retaining consumer used at the strict explicit-colon frontier.
It admits no empty return-bank branch and does not assume a finished stream. -/
lemma DocumentSlot.colonAncestorReturn {start last gram sc n mode width line colon value}
    (source : DocumentSlot start last sc n mode)
    (marked : width ∈ L4YAML.Proofs.RegisterWitness.markedCols sc)
    (bound : ∀ x ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, x ≤ width)
    (completed : ∀ e, SSLComments gram e → Fill n last e mode)
    (comments : SSLComments gram line) (ind : SIndent width line colon)
    (token : GLit ':' colon value) :
    ∀ x ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, x < width →
      ∀ v, SBlockIndented width .blockOut value v →
      ∀ e, SCompactMapTail width v e → ExplValueLine start x e :=
  (source.rewindKey marked bound completed).ancestorReturn comments ind token

end L4YAML.Proofs.StreamAccum.PointerRoute

namespace L4YAML.Proofs.StreamAccum.ContentOwnership
open L4YAML.Surface

/-- After the original key, colon and value have completed, the next question
at the same width inherits the original whole-entry/tail continuation.
The marked-domain input is the scanner's existing preservation relation. -/
lemma At.returnedQuestion {start gram nextGram : SurfPos} {before after : L4YAML.Scanner.ScannerState}
    {width : Nat} {line colon value nextLine q slot : SurfPos}
    (owner : At start gram before width)
    (marks : L4YAML.Proofs.RegisterWitness.MarkedColsIn after
      (width::L4YAML.Proofs.RegisterWitness.markedCols before))
    (comments : SSLComments gram line) (atColon : SIndent width line colon)
    (colonToken : GLit ':' colon value)
    (filled : SBlockIndented width .blockOut value nextLine)
    (atQuestion : SIndent width nextLine q) (questionToken : GLit '?' q slot)
    (key : ∀ e, SSLComments nextGram e → SBlockIndented width .blockOut slot e) :
    At start nextGram after width := by
  obtain ⟨oldQ,oldSlot,oldToken,oldKey,close,older⟩ := owner
  have previous : SBlockMapEntry width oldQ nextLine :=
    .explicit _ _ _ _ _ _ _ oldToken (oldKey line comments) atColon colonToken filled
  refine ⟨q,slot,questionToken,key,?_,?_⟩
  · intro v entry e tail
    exact close nextLine previous e (.cons _ _ _ _ _ atQuestion entry tail)
  · intro x mark below v entry e tail
    have oldMark : x ∈ L4YAML.Proofs.RegisterWitness.markedCols before :=
      (List.mem_cons.mp (marks.mem mark)).resolve_left (Nat.ne_of_lt below)
    exact older x oldMark below nextLine previous e (.cons _ _ _ _ _ atQuestion entry tail)

lemma At.colonAncestorReturn {start gram : SurfPos} {sc : L4YAML.Scanner.ScannerState}
    {width : Nat} {line colon value : SurfPos}
    (owner : At start gram sc width)
    (comments : SSLComments gram line) (ind : SIndent width line colon)
    (token : GLit ':' colon value) :
    ∀ x ∈ L4YAML.Proofs.RegisterWitness.markedCols sc, x < width →
      ∀ v, SBlockIndented width .blockOut value v →
      ∀ e, SCompactMapTail width v e → ExplValueLine start x e := by
  obtain ⟨q,slot,question,key,close,ancestors⟩ := owner
  intro x member older v node e tail
  exact ancestors x member older v
    (.explicit _ _ _ _ _ _ _ question (key line comments) ind token node) e tail
end L4YAML.Proofs.StreamAccum.ContentOwnership
end
