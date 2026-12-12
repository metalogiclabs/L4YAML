import Tests.AdversarialInstantiation
open L4YAML L4YAML.Scanner Tests.AdversarialInstantiation
def suffixChecks (t : ScannerState) (k : SimpleKeyState) : String :=
  let suf := t.tokens.extract (k.tokenIndex + 2) t.tokens.size
  if k.tokenIndex + 1 >= t.tokens.size then "outside"
  else if sameIndentSequenceOpen suf k.pos.col then "open"
  else if suf.any (fun a => a.val == .blockEntry && a.pos.col == k.pos.col) then "dash"
  else if suf.any (fun a => a.val == .blockEntry) then "otherDash"
  else "clear"
def countSpentKeys620 (includeRejected : Bool) (rows : List String) : List (String × Nat) := Id.run do
  let mut counts := []
  for s in rows do
    let states := P166.statesOf s
    let some steps := (if includeRejected then some (states.zip states.tail) else if (scan s).toOption.isSome then P107.stepsOf s else none) | continue
    for (pre, post) in steps do
      if post.simpleKey.possible then
        let kind := if post.simpleKeyAllowed then "replaceable" else "held"
        counts := P111.bumpS counts s!"{kind}/{suffixChecks post post.simpleKey}"
      for k in post.simpleKeyStack do
        if k.possible then counts := P111.bumpS counts s!"stack/{suffixChecks post k}"
      if pre.flowLevel == 0 && post.flowLevel == 0 then
        let .ok (some (prep, ':')) := scanNextToken_preprocess pre | continue
        let k := prep.simpleKey
        if k.possible && k.pos.offset < prep.offset then
          let rel := P191.relOf (P191.lv prep) (P191.lv post)
          counts := P111.bumpS counts s!"spend/{rel}/{suffixChecks prep k}/guard={P217.G post k.pos.col}"
  return counts
def rows620 := P113.allRows ++ P118.extraRows ++ P135.extraRows
#eval rows620.length
#eval countSpentKeys620 false rows620
#eval countSpentKeys620 true rows620
def staleTest620 : String × String := Id.run do
  let some sc := (P166.statesOf ":\n-\na:")[3]? | return ("absent", "absent")
  return (suffixChecks sc sc.simpleKey, suffixChecks sc {sc.simpleKey with tokenIndex := 4})
#eval staleTest620
#guard rows620.length == 792 && staleTest620 == ("clear", "open")
#guard countSpentKeys620 false rows620 == [("held/clear", 1462), ("spend/cons/clear/guard=false", 109), ("replaceable/open", 118), ("replaceable/clear", 64), ("stack/clear", 1378), ("spend/same/clear/guard=false", 13)]
#guard countSpentKeys620 true rows620 == [("held/clear", 1583), ("spend/cons/clear/guard=false", 121), ("replaceable/open", 124), ("replaceable/clear", 77), ("stack/clear", 1496), ("spend/same/clear/guard=false", 13)]
