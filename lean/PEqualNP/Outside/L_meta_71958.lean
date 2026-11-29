import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71958

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [8, 0]⟩, ⟨GateOp.or, [10, 9]⟩, ⟨GateOp.not, [1]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [16, 15]⟩, ⟨GateOp.and, [17, 14]⟩, ⟨GateOp.not, [18]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561383 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71958

theorem PEqualNP.Outside.L_meta_71958 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561383 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71958.witness, PEqualNP.Outside.L_meta_71958.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71958.witness_represents⟩
