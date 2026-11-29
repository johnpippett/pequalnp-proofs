import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73153

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 0]⟩, ⟨GateOp.or, [4, 1]⟩, ⟨GateOp.and, [7, 2]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [10, 9]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [11, 8]⟩, ⟨GateOp.or, [5, 3]⟩, ⟨GateOp.or, [16, 16]⟩, ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.or, [1, 15]⟩, ⟨GateOp.or, [14, 12]⟩, ⟨GateOp.and, [20, 21]⟩, ⟨GateOp.or, [21, 12]⟩, ⟨GateOp.and, [15, 6]⟩, ⟨GateOp.or, [18, 22]⟩, ⟨GateOp.not, [25]⟩], 26⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620194 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73153

theorem PEqualNP.Outside.L_meta_73153 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620194 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73153.witness, PEqualNP.Outside.L_meta_73153.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73153.witness_represents⟩
