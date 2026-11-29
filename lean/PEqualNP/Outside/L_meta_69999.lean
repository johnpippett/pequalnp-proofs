import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69999

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 1]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.and, [10, 13]⟩, ⟨GateOp.or, [14, 6]⟩, ⟨GateOp.or, [3, 15]⟩, ⟨GateOp.or, [16, 15]⟩, ⟨GateOp.or, [17, 12]⟩, ⟨GateOp.and, [18, 19]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672800 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_69999

theorem PEqualNP.Outside.L_meta_69999 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672800 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_69999.witness, PEqualNP.Outside.L_meta_69999.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_69999.witness_represents⟩
