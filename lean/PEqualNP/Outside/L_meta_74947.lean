import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74947

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [5, 2]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.and, [7, 4]⟩, ⟨GateOp.or, [7, 7]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.and, [16, 2]⟩, ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.and, [12, 18]⟩, ⟨GateOp.and, [3, 5]⟩, ⟨GateOp.or, [19, 13]⟩, ⟨GateOp.not, [21]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29089263 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74947

theorem PEqualNP.Outside.L_meta_74947 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 29089263 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74947.witness, PEqualNP.Outside.L_meta_74947.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74947.witness_represents⟩
