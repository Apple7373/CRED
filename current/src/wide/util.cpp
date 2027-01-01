#include "util.h"

#include <chrono>

using namespace std;

namespace util {

    double GetTime(void) {
        struct timeval tv;
        gettimeofday(&tv, NULL);
        return tv.tv_sec + tv.tv_usec * 1e-6;
    }

    double get_sum_double(std::vector<double>& times) {
        double mean = 0.0;
        for (double val : times) {
            mean += val;
        }
        return mean;
    }

    double get_mean_double(std::vector<double>& times) {
        double mean = 0.0;
        for (double val : times) {
            mean += val;
        }
        return mean / times.size();
    }
    double get_var_double(std::vector<double>& times) {
        double mean = get_mean_double(times);
        double var = 0.0;
        for (double val : times) {
            var += (val - mean) * (val - mean);
            //std::cout << val << std::endl;
        }
        return var / times.size();
    }

    // stack of times of start_timer calls
    thread_local static vector<chrono::time_point<std::chrono::steady_clock>> start_times;

    void start_timer()
    {
        start_times.push_back(chrono::steady_clock::now());
    }

    double stop_timer()
    {
        auto stop_time = chrono::steady_clock::now();
        double diff_nano = chrono::duration_cast<chrono::nanoseconds>(stop_time - start_times.back()).count();
        start_times.pop_back();
        return diff_nano / 1.e9;
    }

    Summary Summary::operator*(double x) const
    {
        return { min * x, max * x, avg * x  };
    }


}

namespace std {

    static ListFormat current_list_format = ListFormat::plain;

    void set_list_format(ListFormat format)
    {
        current_list_format = format;
    }

    ListFormat get_list_format()
    {
        return current_list_format;
    }

    std::ostream& operator<<(std::ostream& os, util::Summary s)
    {
        return os << s.min << " - " << s.max << " (avg " << s.avg << ")";
    }

}