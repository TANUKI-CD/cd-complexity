-- Adapted from openai/math for Lean 4.35.0 in cd-complexity (Apache-2.0).
import OAI.Porting.Calendar
import OAI.Computability.BorderVNP.DiagonalSelectedReachedPacket
import OAI.Computability.BorderVNP.DiagonalCalendarRequestsOnOriginalStoredReports
import OAI.Computability.BorderVNP.DiagonalCalendarRunsOnOriginalStoredReports
import OAI.Computability.BorderVNP.DiagonalCalendarSiteOnStoredOriginalReports

/-! # Native execution on the original funded reports of one calendar pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta Elab Term

set_option maxHeartbeats 9000000
set_option maxRecDepth 24000
set_option cleanup.letToHave false

local elab "storedPhysicalProgram%" : term => do
  let pair ← SignedCalendarAt.checkedOriginalReportProgram
    ``SignedCalendarAt.siteDataOnStoredReportsAtOriginalInputs
    ``SignedCalendarAt.requestsOnOriginalStoredReports
    ``SignedCalendarAt.runsOnOriginalStoredReports true

  unless pair.isAppOfArity ``PSigma.mk 4 do throwError "expected the checked native program"
  return pair.appArg!

calendar_def SignedCalendarAt.executionOnStoredOriginalReports
    "The original raw reports and one family of funded returns on that pin yield the complete
native execution. The site, its paid writer and its measured run use those same returns." := storedPhysicalProgram%

end Diagonal

end BorderVNP
end Computability
end OAI
