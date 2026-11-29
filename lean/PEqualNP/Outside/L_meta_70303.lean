import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70303

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.and, [13, 4]⟩, ⟨GateOp.or, [4, 15]⟩, ⟨GateOp.or, [15, 10]⟩, ⟨GateOp.or, [17, 10]⟩, ⟨GateOp.and, [19, 12]⟩, ⟨GateOp.or, [20, 14]⟩, ⟨GateOp.or, [16, 21]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999200 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70303

theorem PEqualNP.Outside.L_meta_70303 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999200 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70303.witness, PEqualNP.Outside.L_meta_70303.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70303.witness_represents⟩
