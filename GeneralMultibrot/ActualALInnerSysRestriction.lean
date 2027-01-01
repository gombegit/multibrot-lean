/- Genuine complete global end covers restricted to inner marked
flowers. The auxiliary Sys requires a third end; the restriction
is legal once the actual number of INNER flowers is at least three.
Pure satellite tails eventually satisfy this after deleting a
finite initial prefix. No false restriction for p≤2. -/
module
public import GeneralMultibrot.CanonicalPhysicalEnds

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
noncomputable section
namespace GeneralMultibrot.ActualALInnerSysRestriction
set_option maxHeartbeats 1000000

theorem actual_fin_has_third {p:ℕ}(hp:3≤p):∀i j:Fin p,∃k:Fin p,k≠i∧k≠j:=by
  intro i j
  let a:Fin p:=⟨0,by omega⟩
  let b:Fin p:=⟨1,by omega⟩
  let c:Fin p:=⟨2,by omega⟩
  have hab:a≠b:=fun h=>by have he:=congrArg Fin.val h;change 0=1 at he;omega
  have hac:a≠c:=fun h=>by have he:=congrArg Fin.val h;change 0=2 at he;omega
  have hbc:b≠c:=fun h=>by have he:=congrArg Fin.val h;change 1=2 at he;omega
  by_cases ha:a≠i∧a≠j
  · exact ⟨a,ha⟩
  by_cases hb:b≠i∧b≠j
  · exact ⟨b,hb⟩
  have ha':a=i∨a=j:=by
    by_cases h:a=i
    · exact Or.inl h
    · exact Or.inr (by by_contra h';exact ha ⟨h,h'⟩)
  have hb':b=i∨b=j:=by
    by_cases h:b=i
    · exact Or.inl h
    · exact Or.inr (by by_contra h';exact hb ⟨h,h'⟩)
  refine ⟨c,?_,?_⟩ <;> intro hc <;> rcases ha' with h|h <;> rcases hb' with h'|h'
  all_goals first | exact hab (h.trans h'.symm) | exact hac (h.trans hc.symm) | exact hbc (h'.trans hc.symm)

theorem actual_inner_Sys {p:ℕ}(hp:3≤p){Y:Set ℂ}{K:Fin p→Set ℂ}
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{N₀:Filter ℂ}
    (H:Sys Y (fun j=>j.elim N₀ (fun i=>𝓝ˢ (K i))) P h):
    Sys Y (fun i=>𝓝ˢ (K i)) (fun i=>P (some i)) (fun i=>h (some i)):=by
  exact ⟨fun i=>H.af (some i),fun i j hne=>H.disj _ _ (fun he=>hne (Option.some.inj he)),actual_fin_has_third hp⟩

end GeneralMultibrot.ActualALInnerSysRestriction
