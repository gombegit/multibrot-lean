/- Convert the exact selected inverse low-path conclusion to an
ordinary real limit without requiring any real-coordinate limit of
an arbitrary peripheral approach path. -/
module
public import GeneralMultibrot.ActualLiftedEndStrip
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_marked_low_im_tendsto {ι:Type*}{l:Filter ι}{u:ι→ℂ}{h:ℝ}
    (hu:∀ᶠ i in l,u i∈S h)(hLow:∀ε>0,∀ᶠ i in l,(u i).im<ε):
    Tendsto (fun i=>(u i).im) l (𝓝 0):=by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    exact hu.mono (fun i hi=>ha.trans hi.1)
  · exact hLow

theorem actual_marked_low_im_positive_translation {ι:Type*}{l:Filter ι}{u:ι→ℂ}
    (hu:Tendsto (fun i=>(u i).im) l (𝓝 0))(n:ℤ):
    Tendsto (fun i=>(u i+n).im) l (𝓝 0):=by simpa [add_im] using hu


/-- A single calibrated first deck shift followed by the actual
selected inverse maps stays low at every marked phase, provided the
literal physical inverse path approaches the corresponding genuine
compact hole. The local inverse low law is used only on the same
selected global branch; no re-lifting of the intermediate rays. -/
theorem actual_marked_selected_low_chain_path {ι ι':Type*}{l:Filter ι}
    {P:ι'→ℂ→ℂ}{h:ι'→ℝ}{p G:ℂ→ℂ}(L:∀i,ActualLiftedEnd p (P i) (h i))
    (hG:MapsTo G (ball 0 1) (ball 0 1))
    (Z:ι'→Set ℂ)(k:ℕ)(idx:ℕ→ι')(n:ℤ)
    {u:ι→ℂ}(hu:∀ᶠ t in l,u t∈S (h (idx 0)))(huLow:∀ε>0,∀ᶠ t in l,(u t).im<ε)
    (hStep:∀j<k,∀v:ι→ℂ,
      (∀ᶠ t in l,v t∈S (h (idx j)))→(∀ε>0,∀ᶠ t in l,(v t).im<ε)→
      (∀O∈𝓝ˢ (Z (idx (j+1))),∀ᶠ t in l,p (G ((L (idx j)).T' (v t)))∈O)→
      ∀ε>0,∀ᶠ t in l,((L (idx (j+1))).T (G ((L (idx j)).T' (v t)))).im<ε):
    let U:=fun t=> (L (idx 0)).T' (u t+n)
    let v:=fun j t=>(L (idx j)).T ((G^[j]) (U t))
    (∀j≤k,∀O∈𝓝ˢ (Z (idx j)),∀ᶠ t in l,p ((G^[j]) (U t))∈O)→
    (∀ᶠ t in l,v 0 t=u t+n)∧
    ∀j≤k,(∀ᶠ t in l,v j t∈S (h (idx j)))∧
      (∀ε>0,∀ᶠ t in l,(v j t).im<ε)∧Tendsto (fun t=>(v j t).im) l (𝓝 0):=by
  intro U v hSource
  have hU:∀ᶠ t in l,U t∈ball (0:ℂ) 1:=hu.mono (fun t ht=>(L (idx 0)).maps' (add_mem ht n))
  have hGI(j:ℕ):∀ᶠ t in l,(G^[j]) (U t)∈ball (0:ℂ) 1:=hU.mono (fun t ht=>(hG.iterate j) ht)
  have hV(j:ℕ):∀ᶠ t in l,v j t∈S (h (idx j)):=(hGI j).mono (fun t ht=>(L (idx j)).maps ht)
  have hV0:∀ᶠ t in l,v 0 t=u t+n:=by
    filter_upwards[hu] with t ht
    change (L (idx 0)).T ((G^[0]) ((L (idx 0)).T' (u t+n)))=u t+n
    rw[iterate_zero,id_eq,(L (idx 0)).right _ (add_mem ht n)]
  have hInv(j:ℕ):∀ᶠ t in l,(L (idx j)).T' (v j t)=(G^[j]) (U t):=by
    filter_upwards[hGI j] with t ht
    exact (L (idx j)).left _ ht
  have hVLow:∀j≤k,∀ε>0,∀ᶠ t in l,(v j t).im<ε:=by
    intro j
    induction j with
    | zero=>
      intro hj ε hε
      filter_upwards[hV0,huLow ε hε] with t ht hti
      simpa[ht,add_im] using hti
    | succ j ih=>
      intro hj
      have hJ:j<k:=by omega
      have hSrc:∀O∈𝓝ˢ (Z (idx (j+1))),∀ᶠ t in l,p (G ((L (idx j)).T' (v j t)))∈O:=by
        intro O hO
        filter_upwards[hInv j,hSource (j+1) hj O hO] with t ht hOt
        rw[ht,←iterate_succ_apply' G]
        exact hOt
      intro ε hε
      have H:=hStep j hJ (v j) (hV j) (ih (by omega)) hSrc ε hε
      filter_upwards[hInv j,H] with t ht hT
      rw[ht,←iterate_succ_apply' G] at hT
      exact hT
  exact ⟨hV0,fun j hj=>⟨hV j,hVLow j hj,actual_marked_low_im_tendsto (hV j) (hVLow j hj)⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
