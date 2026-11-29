import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73303

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 1]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.and, [11, 10]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.or, [17, 2]⟩, ⟨GateOp.or, [14, 4]⟩, ⟨GateOp.not, [19]⟩, ⟨GateOp.not, [18]⟩, ⟨GateOp.or, [18, 13]⟩, ⟨GateOp.and, [19, 22]⟩], 23⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624291 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73303

theorem PEqualNP.Outside.L_meta_73303 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624291 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73303.witness, PEqualNP.Outside.L_meta_73303.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73303.witness_represents⟩
