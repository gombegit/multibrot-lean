/- Elementary genuine homotopy calculus for the actual marked root
stage. These are maps on the literal physical complement sets,
not assumed relative isotopies. Adapted from the mathematical
composition argument of Kurik, MLC/Pseudo.lean (Apache-2.0).
Reconstructed proof source; new check pending. -/
module
public import GeneralMultibrot.ActualPrimitiveMarkedRootStage
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.ActualPrimitiveMarkedRootStage
namespace GeneralMultibrot.ActualPrimitiveMarkedHomotopyCalculus
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
variable {X X' Y Y':Set ℂ}{f g k:ℂ→ℂ}

theorem htp_refl(hf:ContinuousOn f X)(hm:MapsTo f X Y):Htp X Y f f:=
  ⟨fun q=>f q.2,hf.comp continuousOn_snd (fun _ hq=>hq.2),fun _ _=>rfl,fun _ _=>rfl,fun _ hq=>hm hq.2⟩
theorem htp_symm(h:Htp X Y f g):Htp X Y g f:=by
  obtain ⟨H,hH,h0,h1,hM⟩:=h
  let R:ℝ × ℂ→ℝ × ℂ:=fun q=>(1-q.1,q.2)
  have hMap:MapsTo R (Icc (0:ℝ) 1×ˢX) (Icc (0:ℝ) 1×ˢX):=fun q hq=>⟨⟨by linarith[hq.1.2],by linarith[hq.1.1]⟩,hq.2⟩
  exact ⟨H∘R,hH.comp (by unfold R;fun_prop) hMap,
    (fun z hz=>by simpa[R] using h1 z hz),(fun z hz=>by simpa[R] using h0 z hz),hM.comp hMap⟩
theorem htp_mono(h:Htp X Y f g)(hx:X'⊆X)(hy:Y⊆Y'):Htp X' Y' f g:=by
  obtain ⟨H,hH,h0,h1,hM⟩:=h
  have hSub:Icc (0:ℝ) 1×ˢX'⊆Icc (0:ℝ) 1×ˢX:=prod_mono subset_rfl hx
  exact ⟨H,hH.mono hSub,fun z hz=>h0 z (hx hz),fun z hz=>h1 z (hx hz),fun _ hq=>hy (hM (hSub hq))⟩
theorem htp_congr(h:Htp X Y f g){f' g':ℂ→ℂ}(hf:EqOn f' f X)(hg:EqOn g' g X):Htp X Y f' g':=by
  obtain ⟨H,hH,h0,h1,hM⟩:=h
  exact ⟨H,hH,fun z hz=>(h0 z hz).trans (hf hz).symm,
    fun z hz=>(h1 z hz).trans (hg hz).symm,hM⟩
theorem htp_comp_left(h:Htp X Y f g){k:ℂ→ℂ}(hk:ContinuousOn k Y)(hm:MapsTo k Y Y'):
    Htp X Y' (k∘f) (k∘g):=by
  obtain ⟨H,hH,h0,h1,hM⟩:=h
  exact ⟨k∘H,hk.comp hH hM,fun z hz=>congrArg k (h0 z hz),fun z hz=>congrArg k (h1 z hz),hm.comp hM⟩
theorem htp_comp_right(h:Htp X Y f g){k:ℂ→ℂ}(hk:ContinuousOn k X')(hm:MapsTo k X' X):
    Htp X' Y (f∘k) (g∘k):=by
  obtain ⟨H,hH,h0,h1,hM⟩:=h
  let R:ℝ × ℂ→ℝ × ℂ:=fun q=>(q.1,k q.2)
  have hR:ContinuousOn R (Icc (0:ℝ) 1×ˢX'):=continuousOn_fst.prodMk
      (hk.comp continuousOn_snd (fun _ hq=>hq.2))
  have hMap:MapsTo R (Icc (0:ℝ) 1×ˢX') (Icc (0:ℝ) 1×ˢX):=fun q hq=>⟨hq.1,hm hq.2⟩
  exact ⟨H∘R,hH.comp hR hMap,fun z hz=>h0 _ (hm hz),fun z hz=>h1 _ (hm hz),hM.comp hMap⟩
theorem htp_cont_right(h:Htp X Y f g):ContinuousOn g X:=by
  obtain ⟨H,hH,h0,h1,hM⟩:=h
  exact (hH.comp (f:=fun z:ℂ=>((1:ℝ),z)) (by fun_prop)
    (fun z hz=>⟨by simp,hz⟩)).congr (fun z hz=>(h1 z hz).symm)
theorem htp_map_right(h:Htp X Y f g):MapsTo g X Y:=by
  obtain ⟨H,hH,h0,h1,hM⟩:=h
  exact fun z hz=>h1 z hz▸hM ⟨by simp,hz⟩
theorem htp_cont_left(h:Htp X Y f g):ContinuousOn f X:=htp_cont_right (htp_symm h)
theorem htp_map_left(h:Htp X Y f g):MapsTo f X Y:=htp_map_right (htp_symm h)

theorem htp_trans(h:Htp X Y f g)(h':Htp X Y g k):Htp X Y f k:=by
  obtain ⟨H,hH,h0,h1,hM⟩:=h
  obtain ⟨J,hJ,j0,j1,jM⟩:=h'
  let A:=Icc (0:ℝ) 1×ˢX
  let W:ℝ × ℂ→ℂ:=fun p=>if p.1≤1/2 then H (2*p.1,p.2) else J (2*p.1-1,p.2)
  have hL:MapsTo (fun p:ℝ × ℂ=>(2*p.1,p.2)) (A∩{p|p.1≤1/2}) A:=by
    intro p hp
    have he:p.1≤1/2:=hp.2
    exact ⟨⟨by dsimp;linarith[hp.1.1.1],by dsimp;linarith⟩,hp.1.2⟩
  have hR:MapsTo (fun p:ℝ × ℂ=>(2*p.1-1,p.2)) (A∩{p|1/2≤p.1}) A:=by
    intro p hp
    have he:1/2≤p.1:=hp.2
    exact ⟨⟨by dsimp;linarith,by dsimp;linarith[hp.1.1.2]⟩,hp.1.2⟩
  refine ⟨W,?_,?_,?_,?_⟩
  · -- Glue at the genuine middle seam, where both maps equal g.
    unfold W
    apply ContinuousOn.if
    · rintro ⟨t,z⟩ ⟨hz,ht⟩
      have he:t=1/2:=frontier_le_subset_eq (f:=fun p:ℝ × ℂ=>p.1) (g:=fun _=>(1/2:ℝ)) (by fun_prop) (by fun_prop) ht
      subst t
      norm_num
      rw[h1 z hz.2,j0 z hz.2]
    · have hC:IsClosed {q:ℝ × ℂ|q.1≤1/2}:=isClosed_le continuous_fst continuous_const
      exact hH.comp (by fun_prop) (fun p hp=>hL ⟨hp.1,hC.closure_eq▸hp.2⟩)
    · have hC:IsClosed {q:ℝ × ℂ|1/2≤q.1}:=isClosed_le continuous_const continuous_fst
      have hSub:closure ({q:ℝ × ℂ|q.1≤1/2}ᶜ)⊆{q:ℝ × ℂ|1/2≤q.1}:=
        closure_minimal (fun q h=>by
          change ¬q.1≤1/2 at h
          change 1/2≤q.1
          exact (lt_of_not_ge h).le) hC
      exact hJ.comp (by fun_prop) (fun p hp=>hR ⟨hp.1,hSub hp.2⟩)
  · intro z hz
    dsimp only [W]
    rw [if_pos (by norm_num : (0:ℝ)≤1/2),mul_zero]
    exact h0 z hz
  · intro z hz
    have he:W (1,z)=J (1,z):=by
      dsimp only [W]
      rw [if_neg (by norm_num : ¬(1:ℝ)≤1/2)]
      norm_num
    exact he.trans (j1 z hz)
  · intro p hp
    by_cases he:p.1≤1/2
    · rw[show W p=H (2*p.1,p.2) from if_pos he]
      exact hM (hL ⟨hp,he⟩)
    · rw[show W p=J (2*p.1-1,p.2) from if_neg he]
      exact jM (hR ⟨hp,(lt_of_not_ge he).le⟩)

end GeneralMultibrot.ActualPrimitiveMarkedHomotopyCalculus
