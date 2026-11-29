import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70107

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [3, 1]⟩, ⟨GateOp.and, [8, 10]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.and, [5, 14]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.and, [11, 7]⟩, ⟨GateOp.or, [18, 17]⟩, ⟨GateOp.and, [6, 16]⟩, ⟨GateOp.or, [20, 19]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10786979 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70107

theorem PEqualNP.Outside.L_meta_70107 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10786979 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70107.witness, PEqualNP.Outside.L_meta_70107.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70107.witness_represents⟩
