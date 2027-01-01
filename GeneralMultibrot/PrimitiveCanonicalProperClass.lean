/-
SPDX-License-Identifier: Apache-2.0
Physical proper homotopy classification of genuine canonical arcs.
A proper homotopy is lifted through the actual AF covering, and its
uniform compact-escape tails stay on the initial marked low sheets.
Consequently actual homotopic arcs have the same ideal class, and a
nontrivial canonical ideal arc cannot be homotoped off a compact core.
-/
module
public import GeneralMultibrot.PrimitiveActualLowSystem
public import GeneralMultibrot.PrimitiveProperHomotopyTails

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.PrimitiveActualLowSystem
open scoped Classical
namespace GeneralMultibrot.PrimitiveCanonicalProperClass
noncomputable section
set_option maxHeartbeats 4000000

variable {ι : Type} {Y : Set ℂ} {N : ι→Filter ℂ} {P : ι→ℂ→ℂ}
variable {h : ι→ℝ} (H : Sys Y N P h)
variable (L : LowSystem H) (hY : IsOpen Y)

structure MarkedPath (a : Arc P h) where
  path : J→Y
  lift : C(J,ℂ)
  maps : ∀ t : J,lift t∈S (h a.e)
  projects : ∀ t : J,P a.e (lift t)=(path t:ℂ)
  start : ∀ ε>0,∃ δ>0,∀ t : J,(t:ℝ)<δ→(lift t).im<ε
  finish : ∀ ε>0,∃ δ>0,∀ t : J,1-δ<(t:ℝ)→(a.T (lift t)).im<ε

variable {a : Arc P h} (A : MarkedPath (Y:=Y) a)

include H in
theorem path_cont : Continuous A.path := by
  have hc : Continuous (fun t : J=>P a.e (A.lift t)) :=
    (H.af a.e).diff.continuousOn.comp_continuous A.lift.continuous A.maps
  have hm : ∀ t : J,P a.e (A.lift t)∈Y := fun t=>(H.af a.e).maps (A.maps t)
  exact (hc.subtype_mk hm).congr (fun t=>Subtype.ext (A.projects t))

theorem start_collar : ∃ δ>0,∀ t : J,(t:ℝ)<δ→A.path t∈O H L a.e := by
  obtain ⟨δ,hδ,hD⟩ := A.start (L.k a.e) (L.pos a.e)
  exact ⟨δ,hδ,fun t ht=>⟨A.lift t,⟨(A.maps t).1,hD t ht⟩,A.projects t⟩⟩

theorem finish_collar : ∃ δ>0,∀ t : J,1-δ<(t:ℝ)→A.path t∈O H L a.f := by
  obtain ⟨δ,hδ,hD⟩ := A.finish (L.k a.f) (L.pos a.f)
  exact ⟨δ,hδ,fun t ht=>⟨a.T (A.lift t),⟨(a.L.m (A.maps t)).1,hD t ht⟩,
    (a.L.c _ (A.maps t)).trans (A.projects t)⟩⟩

include hY in
/-- A genuine proper homotopy from a canonical marked path lifts
through the original actual universal annular chart. The initial
slice is the prescribed lift, and all intermediate lower/upper
tails retain the original actual low end sheets. -/
theorem marked_homotopy_lift {F : unitInterval×J→Y}
    (hF : IsProperMap F) (hInit : ∀ t : J,F (0,t)=A.path t) :
    ∃ G : C(unitInterval×J,ℂ),
      (∀ (s : unitInterval) (t : J),G (s,t)∈S (h a.e)) ∧
      (∀ (s : unitInterval) (t : J),P a.e (G (s,t))=(F (s,t):ℂ)) ∧
      (∀ t : J,G (0,t)=A.lift t) ∧
      (∃ δ>0,∀ (s : unitInterval) (t : J),(t:ℝ)<δ→G (s,t)∈S (L.k a.e)) ∧
      (∃ δ>0,∀ (s : unitInterval) (t : J),1-δ<(t:ℝ)→a.T (G (s,t))∈S (L.k a.f)) := by
  let t₀ : J := ⟨1/2,by norm_num,by norm_num⟩
  letI : ContractibleSpace J := (convex_Ioo (0:ℝ) 1).contractibleSpace ⟨t₀.val,t₀.property⟩
  letI : LocallyPathConnectedSpace J := (convex_Ioo (0:ℝ) 1).locallyPathConnectedSpace
  letI : ContractibleSpace unitInterval := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by norm_num,by norm_num⟩
  letI : LocallyPathConnectedSpace unitInterval := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  let C := (H.af a.e).actual_cover hY
  let base : S (h a.e) := ⟨A.lift t₀,A.maps t₀⟩
  let FF : C(unitInterval×J,Y) := ⟨F,hF.continuous⟩
  obtain ⟨U,⟨hU0,hU⟩,-⟩ := C.existsUnique_continuousMap_lifts FF (0,t₀) base (by
    apply Subtype.ext
    change P a.e (A.lift t₀)=(F (0,t₀):ℂ)
    rw [hInit];exact A.projects t₀)
  let G : C(unitInterval×J,ℂ) := ⟨fun z=>U z,U.continuous.subtype_val⟩
  have hGm : ∀ (s : unitInterval) (t : J),G (s,t)∈S (h a.e) := fun s t=>(U (s,t)).2
  have hGp : ∀ (s : unitInterval) (t : J),P a.e (G (s,t))=(F (s,t):ℂ) := fun s t=>congrArg Subtype.val (congrFun hU (s,t))
  have hG0 : ∀ t : J,G (0,t)=A.lift t := by
    have hh : ∀ t∈(univ : Set J),P a.e (G (0,t))=P a.e (A.lift t) := by
      intro t _
      rw [hGp,hInit,A.projects]
    exact fun t=>(H.af a.e).uniq isPreconnected_univ
      (G.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn A.lift.continuous.continuousOn
      (fun t _=>hGm 0 t) hh (mem_univ t₀) (congrArg Subtype.val hU0) t trivial
  have hCov : (K H L)ᶜ⊆⋃ i,O H L i := by simp [K]
  obtain ⟨δ,hδ,hD⟩ := proper_uniform_low (O H L) (Oopen H L) (Odisj H L)
    (Kcompact H L) hCov hF a.e (by
      obtain ⟨δ,hδ,hA⟩ := start_collar H L A
      exact ⟨δ,hδ,fun t ht=>(hInit t).symm ▸ hA t ht⟩)
  obtain ⟨ε,hε,hE⟩ := A.start (L.k a.e) (L.pos a.e)
  have hLow : ∃ δ>0,∀ (s : unitInterval) (t : J),(t:ℝ)<δ→G (s,t)∈S (L.k a.e) := by
    refine ⟨min δ ε,lt_min hδ hε,fun s t ht=>?_⟩
    let b : C(unitInterval,ℂ) := ⟨fun y=>G (y,t),G.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have hb : ∀ y,P a.e (b y)∈P a.e '' S (L.k a.e) := by
      intro y
      change P a.e (G (y,t))∈_
      rw [hGp]
      exact hD y t (ht.trans_le (min_le_left _ _))
    exact L.stays a.e b (fun y=>hGm y t) hb (by
      change G (0,t)∈S (L.k a.e)
      rw [hG0];exact ⟨(A.maps t).1,hE t (ht.trans_le (min_le_right _ _))⟩) s
  obtain ⟨δ,hδ,hD⟩ := proper_uniform_high (O H L) (Oopen H L) (Odisj H L)
    (Kcompact H L) hCov hF a.f (by
      obtain ⟨δ,hδ,hA⟩ := finish_collar H L A
      exact ⟨δ,hδ,fun t ht=>(hInit t).symm ▸ hA t ht⟩)
  obtain ⟨ε,hε,hE⟩ := A.finish (L.k a.f) (L.pos a.f)
  have hHigh : ∃ δ>0,∀ (s : unitInterval) (t : J),1-δ<(t:ℝ)→a.T (G (s,t))∈S (L.k a.f) := by
    refine ⟨min δ ε,lt_min hδ hε,fun s t ht=>?_⟩
    let b : C(unitInterval,ℂ) := ⟨fun y=>a.T (G (y,t)),a.L.d.continuousOn.comp_continuous
      (G.continuous.comp (continuous_id.prodMk continuous_const)) (fun y=>hGm y t)⟩
    have hb : ∀ y,P a.f (b y)∈P a.f '' S (L.k a.f) := by
      intro y
      change P a.f (a.T (G (y,t)))∈_
      rw [a.L.c _ (hGm y t),hGp]
      exact hD y t (by have h := min_le_left δ ε;linarith)
    exact L.stays a.f b (fun y=>a.L.m (hGm y t)) hb (by
      change a.T (G (0,t))∈S (L.k a.f)
      rw [hG0];exact ⟨(a.L.m (A.maps t)).1,hE t (by have h:=min_le_right δ ε;linarith)⟩) s
  exact ⟨G,hGm,hGp,hG0,hLow,hHigh⟩

lemma choose_low_time {r s : ℝ} (hr : 0<r) (hs : 0<s) :
    ∃ t : J,(t:ℝ)<r ∧ (t:ℝ)<s := by
  let ε := min r s
  let t : J := ⟨min 1 ε/2,by positivity,by have h:=min_le_left (1:ℝ) ε;linarith⟩
  have h : (t:ℝ)<ε := by
    change min 1 ε/2<ε
    have he : 0<ε := lt_min hr hs
    have hm := min_le_right (1:ℝ) ε
    linarith
  exact ⟨t,h.trans_le (min_le_left _ _),h.trans_le (min_le_right _ _)⟩

lemma choose_high_time {r s : ℝ} (hr : 0<r) (hs : 0<s) :
    ∃ t : J,1-r<(t:ℝ) ∧ 1-s<(t:ℝ) := by
  obtain ⟨t,ht,ht'⟩ := choose_low_time hr hs
  exact ⟨rev t,by change 1-r<1-(t:ℝ);linarith,by change 1-s<1-(t:ℝ);linarith⟩

include H L hY in
/-- The exact converse missing from the truncated canonical diagram:
genuine proper homotopy of two actual canonical leaves implies
equality of their marked oriented ideal arc classes. -/
theorem actual_homotopy_eqv {b : Arc P h} (B : MarkedPath (Y:=Y) b)
    (hAB : PHom A.path B.path) : a.Eqv b := by
  obtain ⟨F,hF,h0,h1⟩ := hAB
  obtain ⟨G,hGm,hGp,hG0,⟨δ,hδ,hLow⟩,⟨ε,hε,hHigh⟩⟩ :=
    marked_homotopy_lift H L hY A hF h0
  obtain ⟨δ',hδ',hBstart⟩ := B.start (L.k b.e) (L.pos b.e)
  obtain ⟨ε',hε',hBfinish⟩ := B.finish (L.k b.f) (L.pos b.f)
  obtain ⟨t₀,ht₀,ht₀'⟩ := choose_low_time hδ hδ'
  obtain ⟨t₁,ht₁,ht₁'⟩ := choose_high_time hε hε'
  have hBa : ∀ t,P a.e (G (1,t))=(B.path t:ℂ) := fun t=> (hGp 1 t).trans (congrArg Subtype.val (h1 t))
  have hEa : B.path t₀∈O H L a.e := ⟨G (1,t₀),hLow 1 t₀ ht₀,hBa t₀⟩
  have hEb : B.path t₀∈O H L b.e :=
    ⟨B.lift t₀,⟨(B.maps t₀).1,hBstart t₀ ht₀'⟩,B.projects t₀⟩
  have he : a.e=b.e := by
    by_contra hn;exact Set.disjoint_left.1 (Odisj H L hn) hEa hEb
  have hFa : B.path t₁∈O H L a.f :=
    ⟨a.T (G (1,t₁)),hHigh 1 t₁ ht₁,(a.L.c _ (hGm 1 t₁)).trans (hBa t₁)⟩
  have hFb : B.path t₁∈O H L b.f :=
    ⟨b.T (B.lift t₁),⟨(b.L.m (B.maps t₁)).1,hBfinish t₁ ht₁'⟩,
      (b.L.c _ (B.maps t₁)).trans (B.projects t₁)⟩
  have hf : a.f=b.f := by
    by_contra hn;exact Set.disjoint_left.1 (Odisj H L hn) hFa hFb
  have hB0 : B.lift t₀∈S (L.k a.e) := he.symm ▸ ⟨(B.maps t₀).1,hBstart t₀ ht₀'⟩
  have hBproj (t : J) : P a.e (B.lift t)=P a.e (G (1,t)) := by
    rw [hBa,he];exact B.projects t
  obtain ⟨n,hn⟩ := L.fibers a.e _ (hLow 1 t₀ ht₀) _ hB0 (hBproj t₀).symm
  letI : PathConnectedSpace J := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Ioo (0:ℝ) 1).isPathConnected ⟨(1/2:ℝ),by norm_num,by norm_num⟩)
  have hBshift : ∀ t,B.lift t=G (1,t)+n := by
    refine fun t=>(H.af a.e).uniq isPreconnected_univ B.lift.continuous.continuousOn
      (((G.continuous.comp (continuous_const.prodMk continuous_id)).add continuous_const).continuousOn)
      (fun t _=>he.symm ▸ B.maps t) (fun t _=>?_ ) (mem_univ t₀) hn t trivial
    change P a.e (B.lift t)=P a.e (G (1,t)+n)
    rw [(H.af a.e).per (hGm 1 t),hBproj]
  have hB1 : b.T (B.lift t₁)∈S (L.k a.f) := hf.symm ▸ ⟨(b.L.m (B.maps t₁)).1,hBfinish t₁ ht₁'⟩
  have hFarP : P a.f (a.T (G (1,t₁)))=P a.f (b.T (B.lift t₁)) := by
    rw [a.L.c _ (hGm 1 t₁),hBa,hf,b.L.c _ (B.maps t₁),B.projects]
  obtain ⟨m,hm⟩ := L.fibers a.f _ (hHigh 1 t₁ ht₁) _ hB1 hFarP
  refine ⟨he,hf,n,m,?_⟩
  have hleft : ContinuousOn (fun z : ℂ=>b.T (z+n)) (S (h a.e)) :=
    b.L.d.continuousOn.comp (by fun_prop) fun z hz=>he ▸ add_mem hz n
  have hright : ContinuousOn (fun z : ℂ=>a.T z+m) (S (h a.e)) := a.L.d.continuousOn.add continuousOn_const
  have hmaps : MapsTo (fun z : ℂ=>b.T (z+n)) (S (h a.e)) (S (h a.f)) :=
    fun z hz=>hf.symm ▸ b.L.m (he ▸ add_mem hz n)
  have heq : ∀ z∈S (h a.e),P a.f (b.T (z+n))=P a.f (a.T z+m) := by
    intro z hz
    rw [(H.af a.f).per (a.L.m hz),a.L.c _ hz,hf,b.L.c _ (he ▸ add_mem hz n),←he,(H.af a.e).per hz]
  exact (H.af a.f).uniq (GeneralMultibrot.CanonicalStripAutomorphism.convex_S _).isPreconnected hleft hright hmaps heq (hGm 1 t₁)
    (by rw [←hBshift,hm])

end
end GeneralMultibrot.PrimitiveCanonicalProperClass
