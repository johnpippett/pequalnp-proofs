import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70000

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 8]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.or, [11, 3]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.or, [12, 1]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [14, 0]⟩, ⟨GateOp.or, [13, 2]⟩, ⟨GateOp.and, [5, 16]⟩, ⟨GateOp.or, [18, 15]⟩, ⟨GateOp.or, [19, 4]⟩, ⟨GateOp.and, [20, 17]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672801 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70000

theorem PEqualNP.Outside.L_meta_70000 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672801 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70000.witness, PEqualNP.Outside.L_meta_70000.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70000.witness_represents⟩
