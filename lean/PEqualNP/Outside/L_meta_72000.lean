import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72000

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.and, [7, 10]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [12, 1]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [2, 0]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.or, [17, 5]⟩, ⟨GateOp.or, [18, 20]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20565477 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_72000

theorem PEqualNP.Outside.L_meta_72000 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20565477 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72000.witness, PEqualNP.Outside.L_meta_72000.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_72000.witness_represents⟩
