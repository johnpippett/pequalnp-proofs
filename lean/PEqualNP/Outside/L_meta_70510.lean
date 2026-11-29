import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70510

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.and, [2, 4]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.and, [7, 16]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.and, [14, 19]⟩, ⟨GateOp.or, [20, 17]⟩, ⟨GateOp.and, [12, 15]⟩, ⟨GateOp.or, [22, 21]⟩, ⟨GateOp.or, [12, 22]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16166112 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70510

theorem PEqualNP.Outside.L_meta_70510 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16166112 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70510.witness, PEqualNP.Outside.L_meta_70510.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70510.witness_represents⟩
