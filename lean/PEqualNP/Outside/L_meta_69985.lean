import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69985

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [10, 7]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [12, 6]⟩, ⟨GateOp.and, [4, 5]⟩, ⟨GateOp.or, [3, 15]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.and, [17, 14]⟩, ⟨GateOp.or, [18, 11]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9670752 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_69985

theorem PEqualNP.Outside.L_meta_69985 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9670752 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_69985.witness, PEqualNP.Outside.L_meta_69985.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_69985.witness_represents⟩
