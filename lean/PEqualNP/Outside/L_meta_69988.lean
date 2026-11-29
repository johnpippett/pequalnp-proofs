import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69988

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [3, 1]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.and, [4, 12]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.and, [15, 14]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [19, 16]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9670755 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_69988

theorem PEqualNP.Outside.L_meta_69988 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9670755 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_69988.witness, PEqualNP.Outside.L_meta_69988.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_69988.witness_represents⟩
