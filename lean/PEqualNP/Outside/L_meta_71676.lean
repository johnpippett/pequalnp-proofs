import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71676

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [5]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.and, [15, 9]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.not, [19]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20430316 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71676

theorem PEqualNP.Outside.L_meta_71676 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20430316 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71676.witness, PEqualNP.Outside.L_meta_71676.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71676.witness_represents⟩
