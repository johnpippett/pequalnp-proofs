import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75208

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 4]⟩, ⟨GateOp.not, [3]⟩, ⟨GateOp.and, [11, 7]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.and, [9, 3]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.or, [9, 0]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.and, [18, 15]⟩, ⟨GateOp.or, [12, 19]⟩, ⟨GateOp.or, [5, 19]⟩, ⟨GateOp.or, [20, 14]⟩, ⟨GateOp.and, [9, 14]⟩, ⟨GateOp.or, [22, 10]⟩], 24⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33144037 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75208

theorem PEqualNP.Outside.L_meta_75208 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33144037 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75208.witness, PEqualNP.Outside.L_meta_75208.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75208.witness_represents⟩
