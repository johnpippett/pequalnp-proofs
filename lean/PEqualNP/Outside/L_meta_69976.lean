import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_69976

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 3]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.and, [11, 5]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [6, 13]⟩, ⟨GateOp.and, [12, 16]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9669696 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_69976

theorem PEqualNP.Outside.L_meta_69976 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9669696 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_69976.witness, PEqualNP.Outside.L_meta_69976.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_69976.witness_represents⟩
