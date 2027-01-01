/- Push the entire genuine physical invariant inner-end family
into the original full marked system (now with its true outer
end) using exactly the same literal paths and contact gaps.
The finite nontrivial gap property is preserved by inclusion
of every genuine inner side-trivial representative. Recover
the complete actual H1 full system without requiring a
separate invariant family or changing deck labels.
Recovered source awaiting fresh verification. -/
module
public import GeneralMultibrot.ActualALInnerInvariantReflection

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.ActualALPhysicalInvariantTransport
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2400000

theorem actual_AL_inner_hop_push {p b:ℕ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (l u:Option (Fin p)→Fin b→ℝ){γ:C(I,ℂ)}
    (hRep:actualTrivialOrHopRep (P:=fun i=>P (some i)) (h:=fun i=>h (some i))
      (fun i=>l (some i)) (fun i=>u (some i)) γ):
    actualTrivialOrHopRep (P:=P) (h:=h) l u γ:=by
  obtain ⟨i,rest⟩:=hRep
  exact ⟨some i,rest⟩

theorem actual_AL_push_inner_physical_realization
    {p m b b':ℕ}{P:Option (Fin p)→ℂ→ℂ}{Q:Option (Fin m)→ℂ→ℂ}
    {h:Option (Fin p)→ℝ}{k:Option (Fin m)→ℝ}
    (l u:Option (Fin p)→Fin b→ℝ)(l' u':Option (Fin m)→Fin b'→ℝ)
    {U:Set ℂ}{f:ℂ→ℂ}(hf:ContinuousOn f U)(C Z Cusp:Set ℂ)
    {x:IntrinsicClass (fun i=>P (some i)) (fun i=>h (some i)) b}
    (X:Set (IntrinsicClass (fun i=>P (some i)) (fun i=>h (some i)) b))
    (hx:PhysicalALRealizes (P:=fun i=>P (some i)) (h:=fun i=>h (some i))
      (Q:=fun i=>Q (some i)) (k:=fun i=>k (some i))
      (fun i=>l (some i)) (fun i=>u (some i))
      (fun i=>l' (some i)) (fun i=>u' (some i)) hf C Z Cusp x X):
    PhysicalALRealizes (P:=P) (h:=h) (Q:=Q) (k:=k) l u l' u' hf C Z Cusp
      (pushInnerClass x) (pushInnerClass '' X):=by
  obtain ⟨γ,hγ,h0,h1,hOut,hNo,hRep,hFin,hChoice⟩:=hx
  refine ⟨γ,hγ,h0,h1,hOut,hNo,(actual_inner_path_rep_iff l u x γ).mp hRep,?_,?_⟩
  · apply hFin.subset
    intro st hst
    exact ⟨hst.1,fun h=>hst.2 (actual_inner_side_trivial_push l' u' h)⟩
  · intro st hst
    rcases hChoice st hst with h|⟨y,hy,hRep⟩
    · exact Or.inl (actual_AL_inner_hop_push l' u' h)
    · exact Or.inr ⟨pushInnerClass y,mem_image_of_mem _ hy,(actual_inner_path_rep_iff l u y _).mp hRep⟩

theorem actual_AL_inner_family_push
    {p m b b':ℕ}{P:Option (Fin p)→ℂ→ℂ}{Q:Option (Fin m)→ℂ→ℂ}
    {h:Option (Fin p)→ℝ}{k:Option (Fin m)→ℝ}
    (num:Option (Fin p)→ℕ)(r:Option (Fin p)→ℕ→ℝ)
    (l u:Option (Fin p)→Fin b→ℝ)(l' u':Option (Fin m)→Fin b'→ℝ)
    {U:Set ℂ}{f:ℂ→ℂ}(hf:ContinuousOn f U)(C Z Cusp:Set ℂ)
    (X:Finset (IntrinsicClass (fun i=>P (some i)) (fun i=>h (some i)) b))
    (hEss:∀x∈X,EssentialMarkedPair (fun i=>num (some i)) (fun i=>r (some i)) x)
    (hReal:∀x∈X,PhysicalALRealizes (P:=fun i=>P (some i)) (h:=fun i=>h (some i))
      (Q:=fun i=>Q (some i)) (k:=fun i=>k (some i))
      (fun i=>l (some i)) (fun i=>u (some i))
      (fun i=>l' (some i)) (fun i=>u' (some i)) hf C Z Cusp x (X:Set _))
    (δ:↥X→C(I,ℂ))(hRep:∀i,actualIntrinsicPathRep (fun i=>l (some i)) (fun i=>u (some i)) i.val (δ i))
    (hI:∀i,InjOn (δ i) (Ioo (0:I) 1))(h0:∀i,δ i 0∈C)(h1:∀i,δ i 1∈C)
    (hDis:∀i j,Disjoint (δ i '' Ioo (0:I) 1) (δ j '' Ioo (0:I) 1)∨δ i '' Ioo (0:I) 1=δ j '' Ioo (0:I) 1):
    ∃F:Finset (IntrinsicClass P h b),∃e:↥X≃↥F,∃γ:↥F→C(I,ℂ),
      (∀i,(e i).val=pushInnerClass i.val∧γ (e i)=δ i)∧
      (∀x∈F,InnerEssentialClass num r x)∧
      (∀x∈F,PhysicalALRealizes (P:=P) (h:=h) (Q:=Q) (k:=k) l u l' u' hf C Z Cusp x (F:Set _))∧
      (∀i,actualIntrinsicPathRep l u i.val (γ i))∧
      (∀i,InjOn (γ i) (Ioo (0:I) 1))∧(∀i,γ i 0∈C)∧(∀i,γ i 1∈C)∧
      ∀i j,Disjoint (γ i '' Ioo (0:I) 1) (γ j '' Ioo (0:I) 1)∨γ i '' Ioo (0:I) 1=γ j '' Ioo (0:I) 1:=by
  classical
  let f:IntrinsicClass (fun i=>P (some i)) (fun i=>h (some i)) b↪IntrinsicClass P h b:=
    ⟨pushInnerClass,push_inner_class_injective⟩
  let F:=X.map f
  have hF:(F:Set (IntrinsicClass P h b))=pushInnerClass '' (X:Set _):=by
    ext x;change x∈X.map f↔_;rw [Finset.mem_map];rfl
  let g:↥X→↥F:=fun i=>⟨f i.val,Finset.mem_map.2 ⟨i.val,i.property,rfl⟩⟩
  have hgb:Bijective g:=by
    constructor
    · intro i j h
      exact Subtype.ext (f.injective (congrArg Subtype.val h))
    · intro x
      obtain ⟨i,hi,he⟩:=Finset.mem_map.1 x.property
      exact ⟨⟨i,hi⟩,Subtype.ext he⟩
  let e:=Equiv.ofBijective g hgb
  let γ:=fun i=>δ (e.symm i)
  refine ⟨F,e,γ,fun i=>⟨rfl,by simp [γ]⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩:=show x∈pushInnerClass '' (X:Set _) from hF ▸ hx
    exact ⟨(show pushInnerClass y∈{z|InnerMarkedClass z} from actual_inner_class_image ▸ mem_range_self y),
      (actual_inner_essential_iff num r y).mp (hEss y hy)⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩:=show x∈pushInnerClass '' (X:Set _) from hF ▸ hx
    rw [hF]
    exact actual_AL_push_inner_physical_realization (P:=P) (h:=h) (Q:=Q) (k:=k) (x:=y) l u l' u' hf C Z Cusp (X:Set _) (hReal y hy)
  · intro i
    have hEq:pushInnerClass (e.symm i).val=i.val:=congrArg Subtype.val (e.apply_symm_apply i)
    rw [←hEq]
    exact (actual_inner_path_rep_iff l u _ _).mp (hRep (e.symm i))
  · intro i;exact hI _
  · intro i;exact h0 _
  · intro i;exact h1 _
  · intro i j;exact hDis _ _

end GeneralMultibrot.ActualALMeasuredSelection
