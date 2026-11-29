import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71916

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 5]⟩, ⟨GateOp.and, [6, 1]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [12, 8]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.or, [14, 10]⟩, ⟨GateOp.or, [3, 14]⟩, ⟨GateOp.or, [9, 16]⟩, ⟨GateOp.and, [13, 17]⟩, ⟨GateOp.or, [2, 17]⟩, ⟨GateOp.or, [15, 3]⟩, ⟨GateOp.or, [12, 20]⟩, ⟨GateOp.not, [18]⟩, ⟨GateOp.and, [21, 22]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561093 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71916

theorem PEqualNP.Outside.L_meta_71916 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561093 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71916.witness, PEqualNP.Outside.L_meta_71916.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71916.witness_represents⟩
