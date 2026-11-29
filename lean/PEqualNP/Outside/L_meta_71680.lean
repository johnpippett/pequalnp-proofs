import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71680

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [10, 4]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.and, [3, 9]⟩, ⟨GateOp.and, [3, 1]⟩, ⟨GateOp.or, [9, 4]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.or, [12, 16]⟩], 17⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20430319 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71680

theorem PEqualNP.Outside.L_meta_71680 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20430319 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71680.witness, PEqualNP.Outside.L_meta_71680.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71680.witness_represents⟩
