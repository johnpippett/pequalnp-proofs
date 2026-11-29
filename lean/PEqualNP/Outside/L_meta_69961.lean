import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69961

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.and, [15, 13]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9640067 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_69961

theorem PEqualNP.Outside.L_meta_69961 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9640067 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_69961.witness, PEqualNP.Outside.L_meta_69961.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_69961.witness_represents⟩
