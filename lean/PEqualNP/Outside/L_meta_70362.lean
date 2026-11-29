import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70362

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 3]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.and, [7, 13]⟩, ⟨GateOp.not, [2]⟩, ⟨GateOp.or, [14, 5]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [20, 15]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15896675 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70362

theorem PEqualNP.Outside.L_meta_70362 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15896675 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70362.witness, PEqualNP.Outside.L_meta_70362.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70362.witness_represents⟩
