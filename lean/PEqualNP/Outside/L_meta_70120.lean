import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70120

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [8, 1]⟩, ⟨GateOp.or, [11, 6]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [12, 2]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.and, [3, 15]⟩, ⟨GateOp.or, [2, 0]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.and, [17, 6]⟩, ⟨GateOp.or, [19, 16]⟩, ⟨GateOp.or, [18, 20]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788002 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70120

theorem PEqualNP.Outside.L_meta_70120 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788002 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70120.witness, PEqualNP.Outside.L_meta_70120.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70120.witness_represents⟩
