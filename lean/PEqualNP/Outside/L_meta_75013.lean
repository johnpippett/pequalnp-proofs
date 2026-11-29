import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75013

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 6]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [7, 11]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.and, [3, 4]⟩, ⟨GateOp.or, [12, 4]⟩, ⟨GateOp.or, [13, 16]⟩], 17⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32742627 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75013

theorem PEqualNP.Outside.L_meta_75013 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32742627 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75013.witness, PEqualNP.Outside.L_meta_75013.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75013.witness_represents⟩
