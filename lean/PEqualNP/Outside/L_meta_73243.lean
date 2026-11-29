import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73243

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [10, 3]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [8, 3]⟩, ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.and, [5, 3]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.not, [16]⟩, ⟨GateOp.not, [8]⟩, ⟨GateOp.and, [19, 15]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [14, 13]⟩, ⟨GateOp.and, [20, 23]⟩, ⟨GateOp.or, [21, 24]⟩, ⟨GateOp.or, [10, 25]⟩], 26⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24621385 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73243

theorem PEqualNP.Outside.L_meta_73243 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24621385 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73243.witness, PEqualNP.Outside.L_meta_73243.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73243.witness_represents⟩
