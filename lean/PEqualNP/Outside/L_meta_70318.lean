import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70318

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 3]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [12, 2]⟩, ⟨GateOp.or, [13, 0]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.and, [13, 10]⟩, ⟨GateOp.or, [16, 11]⟩, ⟨GateOp.and, [15, 17]⟩, ⟨GateOp.or, [18, 5]⟩, ⟨GateOp.and, [19, 13]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999331 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70318

theorem PEqualNP.Outside.L_meta_70318 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 13999331 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70318.witness, PEqualNP.Outside.L_meta_70318.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70318.witness_represents⟩
