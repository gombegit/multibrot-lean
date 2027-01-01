/- Fixed normalized analytic trap -> genuine selected global inverse
component, including the returned critical-value endpoint. This
argument is valid for exterior parameters and needs no MRMT. -/
module
public import GeneralMultibrot.ActualPrimitiveWeakChartPhases
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Classical
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveLinkedFrequentClosure
open GeneralMultibrot.ActualPrimitiveWeakChartPhases
namespace GeneralMultibrot.ActualPrimitiveWeakFixedTrap
set_option autoImplicit false
set_option maxHeartbeats 4000000

def normalizedReturn (d p:ℕ)(A:ℂ→ℂ)(c:ℂ)(z:ℂ):ℂ:=
  A c*((criticalIter d c)^[p]) (z/A c)

/-- General open-map component trap: the true global inverse
component cannot leave W across a frontier that avoids the target.
A fixed connected bridge H contains both marked endpoints. -/
theorem actual_component_trap {F:ℂ→ℂ}(hF:Continuous F)
    {V W H:Set ℂ}(hVo:IsOpen V)(hWo:IsOpen W)(hHc:IsPreconnected H)
    (hHW:H⊆W)(h0:(0:ℂ)∈H)(hEnd:F 0∈H)(hMap:MapsTo F H V)
    (hFr:∀z∈frontier W,F z∉V):
    let E:=connectedComponentIn (F⁻¹'V) 0
    IsOpen E∧H⊆E∧E⊆W∧(0:ℂ)∈E∧F 0∈E∧MapsTo F E V:=by
  dsimp only
  let E:=connectedComponentIn (F⁻¹'V) 0
  have hSub:H⊆E:=hHc.subset_connectedComponentIn h0 hMap
  have hE0:(0:ℂ)∈E:=hSub h0
  have hEEnd:F 0∈E:=hSub hEnd
  have hEW:E⊆W:=by
    apply (isPreconnected_connectedComponentIn : IsPreconnected E).subset_of_closure_inter_subset
      hWo ⟨0,hE0,hHW h0⟩
    intro z hz
    by_contra hW
    have hzFr:z∈frontier W:=by rw[hWo.frontier_eq];exact ⟨hz.1,hW⟩
    exact hFr z hzFr (connectedComponentIn_subset (F ⁻¹' V) 0 hz.2)
  exact ⟨(hVo.preimage hF).connectedComponentIn,hSub,hEW,hE0,hEEnd,connectedComponentIn_subset _ _⟩

/-- Scale conjugacy transforms the TRUE selected component. In the
physical plane, E is not an arbitrarily selected local branch. -/
theorem actual_normalized_global_component {d p:ℕ}{A:ℂ→ℂ}{c:ℂ}
    (hAc:A c≠0)(Q:Set ℂ):
    let G:=normalizedReturn d p A c
    let S:=connectedComponentIn (G⁻¹'Q) 0
    (fun z:ℂ=>A c*z) ⁻¹'S=
      connectedComponentIn (((criticalIter d c)^[p])⁻¹'(target A Q c)) 0:=by
  dsimp only
  let e:ℂ≃ₜℂ:=Homeomorph.mulLeft₀ (A c) hAc
  let f:=((criticalIter d c)^[p])
  let G:=normalizedReturn d p A c
  let X:=f⁻¹'(target A Q c)
  have hRel:∀z:ℂ,G (e z)=e (f z):=by
    intro z
    change A c*f (A c*z/A c)=A c*f z
    rw[mul_comm (A c) z,mul_div_cancel_right₀ _ hAc]
  have hPre:e ⁻¹'(G⁻¹'Q)=X:=by
    ext z
    change G (e z)∈Q ↔ A c*f z∈Q
    rw[hRel]
    rfl
  have h0:e (0:ℂ)=0:=by change A c*0=0;simp
  let S:=connectedComponentIn (G⁻¹'Q) 0
  let E:=connectedComponentIn X 0
  change e ⁻¹'S=E
  by_cases hX:(0:ℂ)∈X
  · have hG:(0:ℂ)∈G⁻¹'Q:=by
      have hh:0∈e⁻¹'(G⁻¹'Q):=hPre.symm ▸ hX
      change e 0∈G⁻¹'Q at hh
      rwa[h0] at hh
    have hSC:IsPreconnected (e ⁻¹'S):=by
      have hh:e ⁻¹'S=e.symm ''S:=by
        ext z
        constructor
        · intro hz;exact ⟨e z,hz,e.symm_apply_apply z⟩
        · rintro ⟨w,hw,rfl⟩;change e (e.symm w)∈S;rwa[e.apply_symm_apply]
      rw[hh]
      exact isPreconnected_connectedComponentIn.image _ e.symm.continuous.continuousOn
    have hS0:0∈e⁻¹'S:=by change e 0∈S;rw[h0];exact mem_connectedComponentIn hG
    have hSX:e⁻¹'S⊆X:=by rw[←hPre];exact preimage_mono (connectedComponentIn_subset _ _)
    refine (hSC.subset_connectedComponentIn hS0 hSX).antisymm ?_
    have hEC:IsPreconnected (e ''E):=isPreconnected_connectedComponentIn.image _ e.continuous.continuousOn
    have hE0:(0:ℂ)∈e ''E:=⟨0,mem_connectedComponentIn hX,h0⟩
    have hEX:e ''E⊆G⁻¹'Q:=by
      rintro _ ⟨z,hz,rfl⟩
      have hh:z∈X:=connectedComponentIn_subset _ _ hz
      rw[←hPre] at hh
      exact hh
    exact fun z hz=>(hEC.subset_connectedComponentIn hE0 hEX) (mem_image_of_mem e hz)
  · have hG:¬(0:ℂ)∈G⁻¹'Q:=by
      intro hh
      apply hX
      rw[←hPre]
      change e 0∈G⁻¹'Q
      rwa[h0]
    dsimp[S,E]
    rw[connectedComponentIn_eq_empty hG,connectedComponentIn_eq_empty hX,preimage_empty]

/-- Normalized frontier trap gives literal physical admissible
return source E with the actual endpoint P_p(c) in E. The compact
normalized trap T is unchanged across nearby parameter samples. -/
theorem actual_weak_chart_selects_admissible_source {d p:ℕ}{A:ℂ→ℂ}{c:ℂ}
    (hA:Continuous A)(hAc:A c≠0)
    (Q W H T:Set ℂ)(hQ:IsOpen Q)(hW:IsOpen W)(hH:IsPreconnected H)
    (hHW:H⊆W)(hWT:W⊆T)(hWQ:W⊆Q)
    (h0:(0:ℂ)∈H)(hEnd:normalizedReturn d p A c 0∈H)
    (hMap:MapsTo (normalizedReturn d p A c) H Q)
    (hFr:∀z∈frontier W,normalizedReturn d p A c z∉Q)
    (hPhase:∃ᶠ x in 𝓝 c,∀i:ℕ,0 < i → i<p→∀w∈T,
      A x*((criticalIter d x)^[i]) (w/A x)∉closure Q):
    ∃D:AdmissibleSource d p c,
      D.V=target A Q c∧
      D.E=connectedComponentIn (((criticalIter d c)^[p])⁻¹'D.V) 0∧
      (∀z∈H,z/A c∈D.E)∧criticalOrbit d c p∈D.E∧
      ∀z∈D.E,A c*z∈T:=by
  let G:=normalizedReturn d p A c
  let S:=connectedComponentIn (G⁻¹'Q) 0
  let E:=(fun z:ℂ=>A c*z) ⁻¹'S
  have hG:Continuous G:=by
    unfold G normalizedReturn
    exact continuous_const.mul ((continuous_orbitPoint_joint d p).comp
      (continuous_const.prodMk (continuous_id.div_const _)))
  obtain ⟨hSo,hHS,hSW,hS0,hSG0,hSQ⟩:=actual_component_trap hG hQ hW hH hHW h0 hEnd hMap hFr
  have hEo:IsOpen E:=hSo.preimage (continuous_const.mul continuous_id)
  have hE0:0∈E:=by change A c*0∈S;simpa using hS0
  have hEV:E⊆target A Q c:=fun z hz=>hWQ (hSW hz)
  have hEeq:E=connectedComponentIn (((criticalIter d c)^[p])⁻¹'(target A Q c)) 0:=
    actual_normalized_global_component hAc Q
  have hRet:MapsTo ((criticalIter d c)^[p]) E (target A Q c):=by
    rw[hEeq]
    exact connectedComponentIn_subset _ _
  have hTrap:∀z∈E,A c*z∈T:=fun z hz=>hWT (hSW hz)
  let D:=actual_weak_admissible_source A hA hAc Q T E hQ hEo hEV hE0 hRet hTrap hPhase
  have hHC:∀z∈H,z/A c∈E:=by
    intro z hz
    change A c*(z/A c)∈S
    rw[←mul_div_assoc,mul_comm (A c) z,mul_div_cancel_right₀ _ hAc]
    exact hHS hz
  have hEP:criticalOrbit d c p∈E:=by
    change A c*criticalOrbit d c p∈S
    change G 0∈S at hSG0
    simpa[G,normalizedReturn,criticalOrbit] using hSG0
  exact ⟨D,rfl,hEeq,hHC,hEP,hTrap⟩

end GeneralMultibrot.ActualPrimitiveWeakFixedTrap
