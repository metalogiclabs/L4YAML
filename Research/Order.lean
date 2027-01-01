import L4YAML.Parser.Composition

open L4YAML L4YAML.TokenParser
namespace Content

abbrev Docs := Array YamlDocument
abbrev Result := Except ScanError Docs

/-- A trace of individual document recognitions, with no output accumulator.
The document recognizer remains a parameter, not a claim of grammar adequacy. -/
abbrev ReaderFn := ParseState → Except ScanError (YamlDocument × ParseState)

def readings (readDoc : ReaderFn) (p : ParseState) (s : StreamState) :
    Nat → Option (List YamlDocument)
  | 0 => some []
  | n+1 =>
    match p.peek? with
    | some .streamEnd => some []
    | none => some []
    | some .documentEnd =>
      readings readDoc (p.tryConsume .documentEnd).2 .afterDocumentEnd n
    | some t =>
      if !s.validNextToken t then none else
      match readDoc p with
      | .error _ => none
      | .ok (d, q) =>
        let (c, r) := ({ q with anchors := #[], anchorIndex := .empty, declaredAnchors := #[], declaredIndex := .empty, nodePositions := #[], currentPath := #[] } : ParseState).tryConsume .documentEnd
        if r.pos == p.pos then none else
        (readings readDoc r (if c then .afterDocumentEnd else .afterDocument) n).map (d :: ·)

/-- All suffixes, including exhausted fuel. This statement alone does not
rule out exhaustion or prove the per-document interpretation. -/
theorem order (n : Nat) (p : ParseState) (s : StreamState) (acc out : Docs)
    (h : parseStreamLoop p acc s n = .ok out) :
    ∃ ds, readings parseDocument p s n = some ds ∧ out.toList = acc.toList ++ ds := by
  induction n generalizing p s acc with
  | zero =>
    simp [parseStreamLoop] at h
    subst out
    exact ⟨[], rfl, by simp⟩
  | succ n ih =>
    rw [parseStreamLoop] at h
    rw [readings]
    split at h
    · simp_all
    · simp_all
    · rename_i he
      simp only [he]
      exact ih _ _ _ h
    · rename_i t hn hd he
      split
      · rename_i h1
        exact (hn (Option.some.inj (he.symm.trans h1))).elim
      · rename_i h1
        simp [he] at h1
      · rename_i h1
        exact (hd (Option.some.inj (he.symm.trans h1))).elim
      rename_i u _ _ hu
      have eq : u = t := Option.some.inj (hu.symm.trans he)
      subst u
      split at h
      · contradiction
      · rename_i hv
        rw [ite_eq_right hv]
        split at h
        · contradiction
        · rename_i d q hr
          simp only [hr]
          try dsimp only at h
          split at h
          · contradiction
          · rename_i hp
            obtain ⟨ds, hs, hout⟩ := ih _ _ _ h
            refine ⟨d :: ds, ?_, by simpa using hout⟩
            exact Eq.trans (ite_eq_right hp) (congrArg (Option.map (fun z => d :: z)) hs)

#print axioms order

/-- All ordinary scalar tokens, for every fuel, style and property context. -/
theorem scalar_payload (p : ParseState) (fuel : Nat) (props : NodeProperties)
    (se : Bool) (c : String) (style : ScalarStyle)
    (h : p.peek? = some (.scalar c style)) :
    parseNodeContent p fuel props se =
      .ok (.scalar { content := c, style, tag := props.tag, anchor := props.anchor }, p.advance) := by
  rw [parseNodeContent, h] <;> rfl

def start (ts : Array (Positioned YamlToken)) : Except ScanError ParseState :=
  ({tokens := ts, trackPositions := false} : ParseState).expect
    .streamStart "STREAM-START"

/-- Exact public output from the ordered document readings. This is a
stream-layer theorem. Scanner, individual documents and compose are shared. -/
theorem public_order (x : String) (out : Docs) (h : parseYaml x = .ok out) :
    ∃ ts p ds, Scanner.scanFiltered x = .ok ts ∧ start ts = .ok p ∧
      readings parseDocument p .initial ts.size = some ds ∧
      out.toList = ds.map YamlDocument.compose := by
  cases hs : Scanner.scanFiltered x with
  | error e => simp [parseYaml, parseYamlRaw, hs] at h
  | ok ts =>
    cases hr : parseStream ts with
    | error e => simp [parseYaml, parseYamlRaw, hs, hr] at h
    | ok raw =>
      simp [parseYaml, parseYamlRaw, hs, hr] at h
      subst out
      change (start ts >>= fun p => parseStreamLoop p #[] .initial ts.size) = .ok raw at hr
      cases hp : start ts with
      | error e => rw [hp] at hr; contradiction
      | ok p =>
        rw [hp] at hr
        change parseStreamLoop p #[] .initial ts.size = .ok raw at hr
        obtain ⟨ds,hd,ho⟩ := order _ _ _ _ _ hr
        exact ⟨ts,p,ds,rfl,hp,hd,by simp [ho]⟩
#print axioms scalar_payload
#print axioms public_order

end Content
