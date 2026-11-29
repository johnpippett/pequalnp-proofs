import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70240

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.and, [4, 4]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [11, 3]⟩, ⟨GateOp.and, [10, 2]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.or, [17, 15]⟩, ⟨GateOp.or, [14, 7]⟩, ⟨GateOp.and, [19, 18]⟩, ⟨GateOp.and, [16, 13]⟩, ⟨GateOp.or, [21, 22]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11836613 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70240

theorem PEqualNP.Outside.L_meta_70240 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11836613 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70240.witness, PEqualNP.Outside.L_meta_70240.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70240.witness_represents⟩
