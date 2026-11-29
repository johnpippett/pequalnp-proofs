import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71898

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [12, 8]⟩, ⟨GateOp.or, [11, 9]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.and, [3, 9]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.and, [16, 18]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20560301 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71898

theorem PEqualNP.Outside.L_meta_71898 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20560301 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71898.witness, PEqualNP.Outside.L_meta_71898.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71898.witness_represents⟩
