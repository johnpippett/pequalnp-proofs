import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73339

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [4]⟩, ⟨GateOp.or, [8, 0]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.or, [12, 6]⟩, ⟨GateOp.and, [13, 15]⟩, ⟨GateOp.and, [9, 10]⟩, ⟨GateOp.and, [7, 9]⟩, ⟨GateOp.or, [17, 16]⟩, ⟨GateOp.not, [19]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624425 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73339

theorem PEqualNP.Outside.L_meta_73339 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624425 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73339.witness, PEqualNP.Outside.L_meta_73339.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73339.witness_represents⟩
