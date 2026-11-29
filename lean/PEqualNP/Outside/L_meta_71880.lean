import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71880

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 0]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20559270 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71880

theorem PEqualNP.Outside.L_meta_71880 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20559270 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71880.witness, PEqualNP.Outside.L_meta_71880.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71880.witness_represents⟩
