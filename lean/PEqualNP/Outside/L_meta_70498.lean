import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70498

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [12, 2]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.and, [8, 14]⟩, ⟨GateOp.or, [1, 16]⟩, ⟨GateOp.or, [7, 14]⟩, ⟨GateOp.and, [15, 18]⟩, ⟨GateOp.or, [20, 17]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16097511 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70498

theorem PEqualNP.Outside.L_meta_70498 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16097511 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70498.witness, PEqualNP.Outside.L_meta_70498.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70498.witness_represents⟩
