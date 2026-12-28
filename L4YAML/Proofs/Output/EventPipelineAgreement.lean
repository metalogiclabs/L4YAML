module

public import L4YAML.Output.EventsIx
public import L4YAML.Parser.Composition
public meta import L4YAML.CapstoneAttr

@[expose] public section Blanket

/-! Independent qualification of the README's marked-stream agreement target
    against the actual event and parser loops.
    The capstone is equality of the marked-to-unmarked projection for all
    input strings, including identical errors, in both native pipelines. -/
open L4YAML L4YAML.Events

namespace L4YAML.Events.EventPipelineAgreement

lemma legacy_loop (ps : TokenParser.ParseState) (acc : Array MarkedDoc)
    (ss : TokenParser.StreamState) (fuel : Nat) :
    (parseStreamMarkedLoop ps acc ss fuel).map (·.map MarkedDoc.doc) =
      TokenParser.parseStreamLoop ps (acc.map MarkedDoc.doc) ss fuel := by
  induction fuel generalizing ps acc ss with
  | zero => rfl
  | succ fuel ih =>
    simp only [parseStreamMarkedLoop, TokenParser.parseStreamLoop]
    split <;> (try simp_all) <;> try rfl
    all_goals split <;> (try simp_all) <;> try rfl
    all_goals split <;> (try simp_all) <;> try rfl
    all_goals split <;> (try simp_all) <;> try rfl

lemma indexed_loop {input : String} (ps : TokenParser.Indexed.ParseStateIx input)
    (acc : Array MarkedDoc) (ss : TokenParser.Indexed.StreamState) (fuel : Nat) :
    (parseStreamMarkedLoopIx ps acc ss fuel).map (·.map MarkedDoc.doc) =
      TokenParser.Indexed.parseStreamLoop ps (acc.map MarkedDoc.doc) ss fuel := by
  induction fuel generalizing ps acc ss with
  | zero => rfl
  | succ fuel ih =>
    simp only [parseStreamMarkedLoopIx, TokenParser.Indexed.parseStreamLoop]
    split <;> (try simp_all) <;> try rfl
    all_goals split <;> (try simp_all) <;> try rfl
    all_goals split <;> (try simp_all) <;> try rfl
    all_goals split <;> (try simp_all) <;> try rfl

lemma legacy_agrees (input : String) :
    (parseYamlRawMarked input).map (·.map MarkedDoc.doc) = TokenParser.parseYamlRaw input := by
  unfold parseYamlRawMarked TokenParser.parseYamlRaw TokenParser.parseStream
  cases h : Scanner.scanFiltered input with
  | error e => rfl
  | ok tokens =>
    simp only [bind, Except.bind]
    cases he : ({tokens := tokens} : TokenParser.ParseState).expect .streamStart "STREAM-START" with
    | error e => rfl
    | ok ps => simpa [he, bind, Except.bind] using legacy_loop ps #[] .initial tokens.size

lemma indexed_agrees (input : String) :
    (parseYamlRawMarkedIx input).map (·.map MarkedDoc.doc) =
      TokenParser.Indexed.parseYamlRawIx input := by
  unfold parseYamlRawMarkedIx TokenParser.Indexed.parseYamlRawIx
    TokenParser.Indexed.scanAndParseIx TokenParser.Indexed.parseStreamIx
  cases h : Scanner.Indexed.ScannerStateIx.scanFilteredIx input with
  | error e => rfl
  | ok tokens =>
    simp only [bind, Except.bind]
    cases he : ({tokens := tokens} : TokenParser.Indexed.ParseStateIx input).expect .streamStart "STREAM-START" with
    | error e => rfl
    | ok ps => simpa [he, bind, Except.bind] using indexed_loop ps #[] .initial tokens.size

/-- Forgetting the document-marker annotations gives exactly the raw parser
    for every input in each pipeline, including all scan/parse errors. -/
@[capstone] theorem marked_raw_agreement (input : String) :
    ((parseYamlRawMarked input).map (·.map MarkedDoc.doc) = TokenParser.parseYamlRaw input) ∧
    ((parseYamlRawMarkedIx input).map (·.map MarkedDoc.doc) =
      TokenParser.Indexed.parseYamlRawIx input) :=
  ⟨legacy_agrees input, indexed_agrees input⟩

end L4YAML.Events.EventPipelineAgreement

end Blanket
