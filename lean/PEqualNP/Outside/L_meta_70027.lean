import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70027

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [13, 5]⟩, ⟨GateOp.or, [8, 14]⟩, ⟨GateOp.and, [11, 5]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.or, [17, 16]⟩, ⟨GateOp.and, [15, 18]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673926 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70027

theorem PEqualNP.Outside.L_meta_70027 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673926 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70027.witness, PEqualNP.Outside.L_meta_70027.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70027.witness_represents⟩
