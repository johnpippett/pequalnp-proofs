import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70324

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 4]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.and, [14, 17]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [18, 16]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 14001383 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70324

theorem PEqualNP.Outside.L_meta_70324 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 14001383 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70324.witness, PEqualNP.Outside.L_meta_70324.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70324.witness_represents⟩
