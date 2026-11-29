import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73411

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [9]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.and, [13, 12]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [2, 10]⟩, ⟨GateOp.and, [11, 15]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.and, [13, 7]⟩, ⟨GateOp.or, [17, 19]⟩, ⟨GateOp.or, [16, 21]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690019 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73411

theorem PEqualNP.Outside.L_meta_73411 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690019 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73411.witness, PEqualNP.Outside.L_meta_73411.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73411.witness_represents⟩
