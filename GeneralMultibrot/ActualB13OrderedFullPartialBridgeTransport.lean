/- SOURCE ONLY. Ordered full raw bands followed by a partial
band cap to the next divider. Transport uses exact nonabelian
relative path classes supplied by the common rank patch,
not the winding about each puncture separately. -/
module
public import GeneralMultibrot.ActualB13RankedPartialBridgeActualAssembly
public import GeneralMultibrot.ActualB13FiniteCapChains
public import GeneralMultibrot.ActualB13PhysicalRankChainClass
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.ActualShortestPortraitSector (phase_lands_iterate)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1

/-- A cap prefix whose physical vertices and all cap classes
are retained, extended by the literal next-divider partial
cap. No recanonicalization of the concatenated path. -/
theorem actual_ordered_full_partial_bridge_transport {O O':Set ℂ}
    {r:ℕ}(x y:ℕ→ℂ)(g h:ℕ→ℝ→ℂ){Qa Qb:ℂ}{g' h':ℝ→ℂ}(F:ℂ→ℂ)
    (hx:x 0∈O)(hy:y 0∈O')(hF0:F (x 0)=y 0)
    (hg:∀j<r,FullPath O (x j) (x (j+1)) (g j))
    (hh:∀j<r,FullPath O' (y j) (y (j+1)) (h j))
    (hFull:∀j<r,Lnd O' (F∘g j) (h j))
    (hLast:FullPath O (x r) Qa g')(hLast':FullPath O' (y r) Qb h')
    (hPartial:Lnd O' (F∘g') h'):
    Lnd O' (F∘join (capChain (x 0) g r) g') (join (capChain (y 0) h r) h'):=by
  have H:=actual_finite_cap_chain_transport x y g h F hx hy hF0 hg hh hFull
  have hJoin:(F∘capChain (x 0) g r) 1=(F∘g') 0:=by
    change F (capChain (x 0) g r 1)=F (g' 0)
    rw[(actual_cap_chain_full_path x g hx hg).2.2.2,hLast.2.2.1]
  have hC:=H.cat hPartial hJoin
  refine hC.congr ?_ (fun _ _=>rfl)
  intro t ht
  change join (F∘capChain (x 0) g r) (F∘g') t=F (join (capChain (x 0) g r) g' t)
  by_cases e:t≤1/2 <;> simp only [ActualB13LandedPathClass.join,Function.comp_apply, e, if_true, if_false]

/-- Every proper point avoids the WHOLE next flower union if
the complete bands avoid it at all points and the partial
band avoids it except at its terminal divider. -/
theorem actual_ordered_full_partial_bridge_safe {O:Set ℂ}
    {r:ℕ}(x:ℕ→ℂ)(g:ℕ→ℝ→ℂ){g':ℝ→ℂ}
    (hx:x 0∈O)(hg:∀j<r,FullPath O (x j) (x (j+1)) (g j))
    (hLast:MapsTo g' I₀ O):
    MapsTo (join (capChain (x 0) g r) g') I₀ O:=by
  have hC:=actual_cap_chain_full_path x g hx hg
  intro t ht
  dsimp[ActualB13LandedPathClass.join]
  split_ifs with e
  · exact hC.2.1 ⟨by linarith[ht.1],by linarith⟩
  · exact hLast ⟨by linarith,by linarith[ht.2]⟩

/-- The physical ordered bridge of a real raw census with one
selected partial target. Each complete band carries its own
unwrapped rank (including the true preperiodic endpoint). -/
def actual_rank_partial_bridge {d N:ℕ}{hd:2≤d}{c a:ℂ}{A B H:ℝ}{Q W:Set ℂ}
    (R:RawRankCensus hd c N a A B H Q W)(j:Fin d)(z:ℂ)(α s:ℝ):ℝ→ℂ:=
  join (capChain a (fun k=>if hk:k<d then directPhysicalRankCap hd c
    (R.v ⟨k,hk⟩) (R.w ⟨k,hk⟩) (R.Uall ⟨k,hk⟩) (R.Vall ⟨k,hk⟩) s else fun _=>a) j.val)
    (directPhysicalRankCap hd c (R.v j) z (R.Uall j) α s)

/-- This is the full-horizon comparison adapter: SAME F on
each genuine forward cap and the SAME partial-cap endpoints.
The actual adjacent vertex relation is used before joining. -/
theorem actual_forward_rank_partial_bridge_transport
    {d N M:ℕ}{hd:2≤d}{a b a₀ b₀:ℂ}
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {A B C D H K:ℝ}{Qa Wa Qb Wb:Set ℂ}
    (Ra:RawRankCensus hd a N a₀ A B H Qa Wa)
    (Rb:RawRankCensus hd b M b₀ C D K Qb Wb)
    (hCa:∀j,Ra.w j=Ra.v (rankSuccessor hd j))
    (hCb:∀j,Rb.w j=Rb.v (rankSuccessor hd j))
    (j:Fin d){za zb:ℂ}{α β s t:ℝ}
    (hα:α∈landingAngles d hd a za)(hβ:β∈landingAngles d hd b zb)
    (hs:0<s)(ht:0<t)(i:ℕ){O O':Set ℂ}(F:ℂ→ℂ)
    (hZa:Oᶜ⊆filledJuliaSet d a)(hZb:O'ᶜ⊆filledJuliaSet d b)
    (hSafea:∀u:Fin d,(criticalIter d a)^[i] (Ra.v u)∈O)
    (hSafeb:∀u:Fin d,(criticalIter d b)^[i] (Rb.v u)∈O')
    (hEnda:(criticalIter d a)^[i] za∈O)(hEndb:(criticalIter d b)^[i] zb∈O')
    (hF:F ((criticalIter d a)^[i] a₀)=(criticalIter d b)^[i] b₀)
    (hFull:∀k:Fin d,k.val<j.val→Lnd O'
      (F∘directPhysicalRankCap hd a ((criticalIter d a)^[i] (Ra.v k)) ((criticalIter d a)^[i] (Ra.w k))
        ((d:ℝ)^i*Ra.Uall k) ((d:ℝ)^i*Ra.Vall k) ((d:ℝ)^i*s))
      (directPhysicalRankCap hd b ((criticalIter d b)^[i] (Rb.v k)) ((criticalIter d b)^[i] (Rb.w k))
        ((d:ℝ)^i*Rb.Uall k) ((d:ℝ)^i*Rb.Vall k) ((d:ℝ)^i*t)))
    (hPartial:Lnd O'
      (F∘directPhysicalRankCap hd a ((criticalIter d a)^[i] (Ra.v j)) ((criticalIter d a)^[i] za)
        ((d:ℝ)^i*Ra.Uall j) ((d:ℝ)^i*α) ((d:ℝ)^i*s))
      (directPhysicalRankCap hd b ((criticalIter d b)^[i] (Rb.v j)) ((criticalIter d b)^[i] zb)
        ((d:ℝ)^i*Rb.Uall j) ((d:ℝ)^i*β) ((d:ℝ)^i*t))):
    Lnd O' (F∘(criticalIter d a)^[i]∘actual_rank_partial_bridge Ra j za α s)
      ((criticalIter d b)^[i]∘actual_rank_partial_bridge Rb j zb β t):=by
  let fa:ℂ→ℂ:=(criticalIter d a)^[i]
  let fb:ℂ→ℂ:=(criticalIter d b)^[i]
  let x:=fun k:ℕ=>if hk:k<d then fa (Ra.v ⟨k,hk⟩) else fa a₀
  let y:=fun k:ℕ=>if hk:k<d then fb (Rb.v ⟨k,hk⟩) else fb b₀
  let g:=fun k:ℕ=>fa ∘ (if hk:k<d then directPhysicalRankCap hd a
    (Ra.v ⟨k,hk⟩) (Ra.w ⟨k,hk⟩) (Ra.Uall ⟨k,hk⟩) (Ra.Vall ⟨k,hk⟩) s else fun _=>a₀)
  let h:=fun k:ℕ=>fb ∘ (if hk:k<d then directPhysicalRankCap hd b
    (Rb.v ⟨k,hk⟩) (Rb.w ⟨k,hk⟩) (Rb.Uall ⟨k,hk⟩) (Rb.Vall ⟨k,hk⟩) t else fun _=>b₀)
  let g':=fa∘directPhysicalRankCap hd a (Ra.v j) za (Ra.Uall j) α s
  let h':=fb∘directPhysicalRankCap hd b (Rb.v j) zb (Rb.Uall j) β t
  have hx0:x 0=fa a₀:=by simp[x,Ra.v0,show 0<d by omega]
  have hy0:y 0=fb b₀:=by simp[y,Rb.v0,show 0<d by omega]
  have hSafe0:x 0∈O:=by rw[hx0,←Ra.v0];exact hSafea _
  have hSafe0':y 0∈O':=by rw[hy0,←Rb.v0];exact hSafeb _
  have hF0:F (x 0)=y 0:=by rwa[hx0,hy0]
  have hPathA {u v:ℂ}{U V:ℝ}(hU:U∈landingAngles d hd a u)(hV:V∈landingAngles d hd a v)
      (hu:fa u∈O)(hv:fa v∈O):
      FullPath O (fa u) (fa v) (fa∘directPhysicalRankCap hd a u v U V s):=by
    have H:=actual_direct_rank_cap_full_path hd ha (phase_lands_iterate hd ha hU i)
      (phase_lands_iterate hd ha hV i) (mul_pos (pow_pos (show (0:ℝ)<d by positivity) i) hs) hZa
      (by simpa using! hu) (by simpa using! hv)
    have e:EqOn (fa∘directPhysicalRankCap hd a u v U V s)
        (directPhysicalRankCap hd a (fa u) (fa v) ((d:ℝ)^i*U) ((d:ℝ)^i*V) ((d:ℝ)^i*s)) I₁:=
      fun _ ht=>actual_direct_physical_rank_cap_forward hd ha hs i _ ht
    exact ⟨H.1.congr e,fun _ ht=>by rw [e ht]; simpa using! H.2.1 ht,
      (e zI).trans H.2.2.1,(e oI).trans H.2.2.2⟩
  have hPathB {u v:ℂ}{U V:ℝ}(hU:U∈landingAngles d hd b u)(hV:V∈landingAngles d hd b v)
      (hu:fb u∈O')(hv:fb v∈O'):
      FullPath O' (fb u) (fb v) (fb∘directPhysicalRankCap hd b u v U V t):=by
    have H:=actual_direct_rank_cap_full_path hd hb (phase_lands_iterate hd hb hU i)
      (phase_lands_iterate hd hb hV i) (mul_pos (pow_pos (show (0:ℝ)<d by positivity) i) ht) hZb
      (by simpa using! hu) (by simpa using! hv)
    have e:EqOn (fb∘directPhysicalRankCap hd b u v U V t)
        (directPhysicalRankCap hd b (fb u) (fb v) ((d:ℝ)^i*U) ((d:ℝ)^i*V) ((d:ℝ)^i*t)) I₁:=
      fun _ hs=>actual_direct_physical_rank_cap_forward hd hb ht i _ hs
    exact ⟨H.1.congr e,fun z hz=>by rw [e hz]; simpa using! H.2.1 hz,
      (e zI).trans H.2.2.1,(e oI).trans H.2.2.2⟩
  have hG(k:ℕ)(hk:k<j.val):FullPath O (x k) (x (k+1)) (g k):=by
    let l:Fin d:=⟨k,hk.trans j.isLt⟩
    have hlt:k+1<d:=by have:=j.isLt;omega
    have hNext:rankSuccessor hd l=⟨k+1,hlt⟩:=Fin.ext (Nat.mod_eq_of_lt hlt)
    have h:=hPathA (Ra.vLand l) (Ra.wLand l) (hSafea l) (hCa l ▸ hSafea (rankSuccessor hd l))
    rw[hCa l,hNext] at h
    simpa[g,x,l,hk.trans j.isLt,hlt,hCa l,hNext] using h
  have hH(k:ℕ)(hk:k<j.val):FullPath O' (y k) (y (k+1)) (h k):=by
    let l:Fin d:=⟨k,hk.trans j.isLt⟩
    have hlt:k+1<d:=by have:=j.isLt;omega
    have hNext:rankSuccessor hd l=⟨k+1,hlt⟩:=Fin.ext (Nat.mod_eq_of_lt hlt)
    have hpath:=hPathB (Rb.vLand l) (Rb.wLand l) (hSafeb l) (hCb l ▸ hSafeb (rankSuccessor hd l))
    rw[hCb l,hNext] at hpath
    simpa[h,y,l,hk.trans j.isLt,hlt,hCb l,hNext] using hpath
  have hClass(k:ℕ)(hk:k<j.val):Lnd O' (F∘g k) (h k):=by
    let l:Fin d:=⟨k,hk.trans j.isLt⟩
    refine (hFull l hk).congr ?_ ?_
    · intro z hz
      simp only[g,dif_pos (hk.trans j.isLt),Function.comp_apply]
      exact congrArg F (actual_direct_physical_rank_cap_forward hd ha hs i z hz).symm
    · intro z hz
      simp only[h,dif_pos (hk.trans j.isLt)]
      exact (actual_direct_physical_rank_cap_forward hd hb ht i z hz).symm
  have hG':FullPath O (x j.val) (fa za) g':=by
    simpa[x,j.isLt,g'] using hPathA (Ra.vLand j) hα (hSafea j) hEnda
  have hH':FullPath O' (y j.val) (fb zb) h':=by
    simpa[y,j.isLt,h'] using hPathB (Rb.vLand j) hβ (hSafeb j) hEndb
  have hC':Lnd O' (F∘g') h':=hPartial.congr
    (fun z hz=>congrArg F (actual_direct_physical_rank_cap_forward hd ha hs i z hz).symm)
    (fun z hz=>(actual_direct_physical_rank_cap_forward hd hb ht i z hz).symm)
  have hC:=actual_ordered_full_partial_bridge_transport x y g h F hSafe0 hSafe0' hF0 hG hH hClass hG' hH' hC'
  -- Composition distributes over the literal concatenation and caps.
  rw[hx0,hy0] at hC
  refine hC.congr ?_ ?_
  · intro z hz
    change F (join (capChain (fa a₀) g j.val) g' z)=F (fa (actual_rank_partial_bridge Ra j za α s z))
    congr 1
    unfold actual_rank_partial_bridge
    unfold g
    rw[←capChain_comp]
    by_cases e:z≤1/2 <;> simp only [ActualB13LandedPathClass.join,Function.comp_apply, e, if_true, if_false,g']
  · intro z hz
    change join (capChain (fb b₀) h j.val) h' z=fb (actual_rank_partial_bridge Rb j zb β t z)
    unfold actual_rank_partial_bridge
    unfold h
    rw[←capChain_comp]
    by_cases e:z≤1/2 <;> simp only [ActualB13LandedPathClass.join,Function.comp_apply, e, if_true, if_false,h']

end GeneralMultibrot.ActualNormalizedFilledEnd
