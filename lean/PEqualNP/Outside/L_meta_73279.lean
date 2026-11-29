import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73279

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [4]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [10, 9]⟩, ⟨GateOp.and, [8, 11]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.and, [8, 0]⟩, ⟨GateOp.and, [7, 12]⟩, ⟨GateOp.and, [0, 2]⟩, ⟨GateOp.or, [13, 18]⟩, ⟨GateOp.or, [15, 14]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.not, [22]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24622435 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73279

theorem PEqualNP.Outside.L_meta_73279 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24622435 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73279.witness, PEqualNP.Outside.L_meta_73279.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73279.witness_represents⟩
