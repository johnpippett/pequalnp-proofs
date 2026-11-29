import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75007

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [1]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [7, 7]⟩, ⟨GateOp.and, [11, 7]⟩, ⟨GateOp.and, [10, 6]⟩, ⟨GateOp.not, [5]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.or, [15, 12]⟩, ⟨GateOp.or, [18, 14]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32742563 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75007

theorem PEqualNP.Outside.L_meta_75007 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32742563 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75007.witness, PEqualNP.Outside.L_meta_75007.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75007.witness_represents⟩
