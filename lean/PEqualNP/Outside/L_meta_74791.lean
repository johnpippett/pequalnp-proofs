import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74791

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [1]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.or, [0, 14]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.or, [17, 13]⟩, ⟨GateOp.and, [17, 14]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.and, [20, 18]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983911 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74791

theorem PEqualNP.Outside.L_meta_74791 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983911 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74791.witness, PEqualNP.Outside.L_meta_74791.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74791.witness_represents⟩
