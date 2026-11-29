import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70357

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 5]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.and, [3, 10]⟩, ⟨GateOp.or, [4, 1]⟩, ⟨GateOp.or, [13, 2]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.and, [11, 4]⟩, ⟨GateOp.or, [17, 12]⟩, ⟨GateOp.or, [16, 18]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15895648 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70357

theorem PEqualNP.Outside.L_meta_70357 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15895648 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70357.witness, PEqualNP.Outside.L_meta_70357.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70357.witness_represents⟩
