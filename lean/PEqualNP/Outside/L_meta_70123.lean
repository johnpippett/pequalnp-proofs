import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70123

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.or, [2, 0]⟩, ⟨GateOp.or, [13, 8]⟩, ⟨GateOp.or, [1, 14]⟩, ⟨GateOp.and, [15, 12]⟩, ⟨GateOp.or, [16, 5]⟩, ⟨GateOp.or, [11, 2]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.and, [19, 18]⟩, ⟨GateOp.or, [16, 20]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788005 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70123

theorem PEqualNP.Outside.L_meta_70123 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788005 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70123.witness, PEqualNP.Outside.L_meta_70123.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70123.witness_represents⟩
