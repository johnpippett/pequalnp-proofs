import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70311

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [5]⟩, ⟨GateOp.and, [8, 2]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [6, 1]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.and, [7, 3]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.or, [11, 16]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.and, [19, 13]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.not, [22]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999297 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70311

theorem PEqualNP.Outside.L_meta_70311 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999297 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70311.witness, PEqualNP.Outside.L_meta_70311.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70311.witness_represents⟩
