import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70129

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [16, 7]⟩, ⟨GateOp.or, [1, 14]⟩, ⟨GateOp.or, [13, 18]⟩, ⟨GateOp.and, [17, 19]⟩, ⟨GateOp.or, [15, 20]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788069 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70129

theorem PEqualNP.Outside.L_meta_70129 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788069 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70129.witness, PEqualNP.Outside.L_meta_70129.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70129.witness_represents⟩
