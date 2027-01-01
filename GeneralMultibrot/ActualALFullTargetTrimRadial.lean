/- Exact physical OUTER and inner positive trim, including equality height.
   The original and trimmed exteriors are related by the SAME explicit
   radial forward and inverse maps used for geometric proper classes. -/
module
public import GeneralMultibrot.ActualALTrimmedSewnTarget
public import GeneralMultibrot.ActualALSewnEscapeArch
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.ActualALTrimmedSewnTarget
open GeneralMultibrot.ActualALSewnEscapeArch
namespace GeneralMultibrot.ActualALFullTargetTrimRadial
set_option maxHeartbeats 3200000
variable {p:ℕ}[NeZero p]{U:Set ℂ}{Q:Fin p→Set ℂ}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (H:Sys (physicalDomain U Q) (physicalF U Q) P h)(L:LowSystem H)
variable (V:ZMod p→Set ℂ)(y:Fin p→ℝ)(r₀:ℝ)
def fullCut:Option (Fin p)→ℝ:=fun e=>e.elim r₀ y

theorem actual_full_trimmed_target_eq {J:Set ℂ}(hJ:TauCeti.IsJordanDomain J)(hJU:closure J⊆U)
    (hr₀:0<r₀)(hrL:r₀<L.k none/2)
    (hOuter:U\closure J=P none '' S r₀)
    (hFront:frontier J=(fun t:ℝ=>P none ((t:ℂ)+(r₀:ℂ)*I)) '' Icc 0 1)
    (hy:∀i,0<y i∧y i<L.k (some i)/2)
    (hT:∀i:ZMod p,V i=Q (phase i)∪P (some (phase i)) '' S (y (phase i))∧
      frontier (V i)=(fun t:ℝ=>P (some (phase i)) ((t:ℂ)+(y (phase i):ℂ)*I)) '' Icc 0 1):
    trimmed H L (fullCut y r₀)=J\⋃ i:ZMod p,closure (V i):=by
  have hInner:=actual_trimmed_sewn_target_eq H L V y hy hT
  have hr₀K:r₀<L.k none:=hrL.trans (half_lt_self (L.pos _))
  have hr₀h:r₀<h none:=hr₀K.trans_le ((L.half _).trans (half_le_self (H.pos _).le))
  ext z
  constructor
  · intro hz
    have hzT:z∈trimmed H L (cut y):=by
      refine ⟨hz.1,?_⟩;intro e w hw he
      cases e with
      | none=>exact hw.1
      | some k=>exact hz.2 _ w hw he
    have hzI:z∈U\⋃i:ZMod p,closure (V i):=hInner ▸ hzT
    refine ⟨?_,hzI.2⟩
    have hzC:z∈closure J:=by
      by_contra hn
      have hzL:z∈P none '' S r₀:=hOuter ▸ (show z∈U\closure J from ⟨hzI.1,hn⟩)
      obtain ⟨a,ha,he⟩:=hzL
      exact not_lt_of_ge ha.2.le (hz.2 none a ⟨ha.1,ha.2.trans hr₀K⟩ he)
    by_contra hn
    have hzF:z∈frontier J:=hJ.isOpen.frontier_eq.symm ▸ ⟨hzC,hn⟩
    rw[hFront] at hzF
    obtain ⟨a,ha,he⟩:=hzF
    let w:ℂ:=(a:ℂ)+(r₀:ℂ)*I
    have hw:w∈S (L.k none):=by simp[w,S,hr₀,hr₀K]
    have hm:=hz.2 none w hw he
    simpa [w,fullCut] using hm
  · intro hz
    have hzI:z∈U\⋃i:ZMod p,closure (V i):=⟨hJU (subset_closure hz.1),hz.2⟩
    have hzT:z∈trimmed H L (cut y):=hInner.symm ▸ hzI
    refine ⟨hzT.1,?_⟩
    intro e w hw he
    cases e with
    | some k=>exact hzT.2 _ w hw he
    | none=>
      change r₀<w.im
      by_contra! hn
      rcases lt_or_eq_of_le hn with hh|hh
      · have hf:z∈U\closure J:=hOuter.symm ▸ ⟨w,⟨hw.1,hh⟩,he⟩
        exact hf.2 (subset_closure hz.1)
      · have hRep:w=(w.re:ℂ)+(r₀:ℂ)*I:=by rw[←hh];exact (Complex.re_add_im w).symm
        have hf:=actual_all_target_contour_values (H.af none) hr₀ hr₀h hFront w.re
        rw[←hRep,he] at hf
        exact (hJ.isOpen.frontier_eq ▸ hf).2 hz.1

theorem actual_full_trim_radial (C:PhysicalHoles U Q){J:Set ℂ}(hJ:TauCeti.IsJordanDomain J)(hJU:closure J⊆U)
    (hr₀:0<r₀)(hrL:r₀<L.k none/2)
    (hOuter:U\closure J=P none '' S r₀)
    (hFront:frontier J=(fun t:ℝ=>P none ((t:ℂ)+(r₀:ℂ)*I)) '' Icc 0 1)
    (hy:∀i,0<y i∧y i<L.k (some i)/2)
    (hT:∀i:ZMod p,V i=Q (phase i)∪P (some (phase i)) '' S (y (phase i))∧
      frontier (V i)=(fun t:ℝ=>P (some (phase i)) ((t:ℂ)+(y (phase i):ℂ)*I)) '' Icc 0 1):
    trimmed H L (fun _=>0)=physicalDomain U Q∧
    trimmed H L (fullCut y r₀)=J\⋃ i:ZMod p,closure (V i)∧
    ∃E:trimmed H L (fun _=>0)≃ₜtrimmed H L (fullCut y r₀),
      (∀x,(E x:ℂ)=radialMap H L (fun _=>0) (fun e=>radialPush (fullCut y r₀ e) (L.k e/2)) x)∧
      (∀x,(E.symm x:ℂ)=radialMap H L (fullCut y r₀) (fun e=>radialPull (fullCut y r₀ e) (L.k e/2)) x):=by
  have hComp:∀C:Set ℂ,IsCompact C→C⊆physicalDomain U Q→∀i,Cᶜ∈physicalF U Q i:=by
    intro W hW hWY e
    cases e with
    | none=>exact ⟨W,(hWY.trans diff_subset),hW,subset_rfl⟩
    | some i=>
      change Wᶜ∈𝓝ˢ (Q i)
      refine hW.isClosed.isOpen_compl.mem_nhdsSet.mpr ?_
      exact fun z hz hzW=>(hWY hzW).2 (mem_iUnion.2 ⟨i,hz⟩)
  have hA:∀e,0≤fullCut y r₀ e∧fullCut y r₀ e<L.k e/2:=by
    rintro (_|i)
    · exact ⟨hr₀.le,hrL⟩
    · exact ⟨(hy i).1.le,(hy i).2⟩
  have h0:trimmed H L (fun _=>0)=physicalDomain U Q:=by
    ext z;exact ⟨fun hz=>hz.1,fun hz=>⟨hz,fun _ _ hw _=>hw.1⟩⟩
  exact ⟨h0,actual_full_trimmed_target_eq H L V y r₀ hJ hJU hr₀ hrL hOuter hFront hy hT,
    actual_low_trim_homeomorph H L C.openDomain hComp _ hA⟩

end GeneralMultibrot.ActualALFullTargetTrimRadial
